#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""image_organizer.py - 图片分类整理与压缩工具 (GUI)

功能:
- 连接 OpenAI 兼容视觉模型服务(默认 http://localhost:8080/v1),递归扫描文件夹图片
- 按内容分类显示缩略图(人像/风景食物场景/动漫/手绘草稿/游戏截图/手机截图/电脑截图/
  表情包/二维码/其它),超长超宽截图切片后仔细分析;游戏截图可按游戏名分组
- 识别阶段只读,绝不修改原始文件
- 大于 5MB 的非动图单独成类(与内容分类可重复),按修改时间/大小排序,勾选后一键压缩
- 【删除图片】移入回收站;【压缩图片】先备份原图到 R:\\ 再以 JPEG 质量 90% 覆盖
  (保留原扩展名,即使扩展名与实际格式不符也只压成 JPEG 字节,不改名),完成后弹窗
  逐行列出 文件名-原始大小-压缩后大小
- 缩略图仿资源管理器大图标: 缩略图下方左对齐显示 文件名/长宽/实际格式/大小/修改日期
"""

import base64
import io
import json
import os
import queue
import re
import shutil
import struct
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
import uuid
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime

import tkinter as tk
from tkinter import filedialog, messagebox, ttk

from PIL import Image, ImageOps, ImageTk
from PIL.TiffImagePlugin import TiffImageFile
from send2trash import send2trash

# Pillow 10+ 用 Image.Resampling.LANCZOS,旧版用 Image.LANCZOS
try:
    RESAMPLE_LANCZOS = Image.Resampling.LANCZOS
except AttributeError:  # pragma: no cover - 旧 Pillow
    RESAMPLE_LANCZOS = Image.LANCZOS

IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".gif", ".bmp", ".webp", ".tif", ".tiff"}
THUMB_BOX = 112          # 缩略图边长(px)
LLM_MAX_SIDE = 640       # 送模型前缩图最长边(缩小大图加速识别;小图不放大)
LLM_JPEG_QUALITY = 85    # 送模型的压缩副本质量
SAVE_JPEG_QUALITY = 90   # 【压缩图片】按钮的 JPEG 质量
BIG_BYTES = 5 * 1024 * 1024  # 大图分类阈值
DEFAULT_BASE_URL = "http://localhost:8080/v1"
API_KEY = "none"         # 本地 llama.cpp 后端不校验
MODEL = "dummy"          # llama.cpp 后端不校验模型名
MAX_IMAGES_PER_REQ = 24  # 每次请求最多图片张数(切片计入)
MAX_ITEMS_PER_REQ = 16   # 每次请求最多项目数(实测批量越大越快)
LLM_MAX_TOKENS = 3072    # 关闭思考后 JSON 输出很短,批量大时留余量
MAX_TRIES = 2            # 每批请求轮数
PARALLEL_REQS = 3        # 并发识别请求数(内存大,3并发吞吐更高)
PREP_THREADS = 4         # 流水线预读线程数(提前解码/缩图/编码下一批)
PREP_LOOKAHEAD = 6       # 预读缓冲批次数(内存大可多缓冲,识别线程零等待)
PAGE_SIZE = 1000         # 每页最大缩略图数量(实际按缩略图大小折算,见 _per_page:
                         # 大缩略图时自动减少,防止页面总高超 Win32 子窗口坐标极限导致渲染截断)
CELLS_PER_TICK = 40      # 格子分片构建: 每次事件循环建40个(主线程永不阻塞)
THUMB_CACHE_MAX = 6000   # 缩略图内存缓存上限(大内存机器可多缓存,减少重复解码)
SEL_BG = "#cfe0f5"       # 勾选中缩略图的底色(含下方文字整块高亮)
WATCH_INTERVAL = 3000    # 外部修改/删除检测间隔(ms)
TREE_REFRESH_SEC = 2.0   # 识别中分类树/视图重建节流间隔(十几万张时每秒重建太重)
STATUS_REFRESH_SEC = 0.5 # 识别中状态栏刷新节流间隔
APP_VERSION = "0.2.29.51"   # 版本号: 每次修改末位+1
APP_DESC = "AI批量识别分类聊天图片,一键安全删除/压缩,支持原图保护"  # 核心功能简介(标题栏)
# 扫描读取信息并行线程数: 跟随CPU线程数,上限32。
# 扫描线程只读文件头(尺寸/格式/EXIF)不解码像素,每线程仅约1-2MB,
# 32线程总计几十MB可忽略;真正的内存大户是分析阶段的预读解码线程(固定4个)
SCAN_THREADS = min(os.cpu_count() or 4, 32)


def backup_root():
    """备份根目录: R 盘存在用 R:\\ImageOrganizer_Backup,否则回退到用户临时目录。"""
    if os.path.isdir("R:\\"):
        return r"R:\ImageOrganizer_Backup"
    return os.path.join(tempfile.gettempdir(), "ImageOrganizer_Backup")


def app_dir():
    """程序目录: 源码运行=py所在目录,打包exe后=exe所在目录。"""
    if getattr(sys, "frozen", False):  # PyInstaller 打包后
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


CONFIG_PATH = os.path.join(app_dir(), "image_organizer_config.json")
PROGRESS_PATH = os.path.join(app_dir(), "image_organizer_progress.json")  # 识别进度(崩溃恢复用)
LOG_PATH = os.path.join(app_dir(), "image_organizer.log")                 # 运行日志
LOG_INTERVAL_MS = 60 * 1000  # 每分钟记录一次进度

# 分类定义: (代码, 显示名, 所属分组; None 表示顶层)
CATEGORIES = [
    ("portrait_photo",   "人像照片",             None),
    ("animal_photo",     "动物照片",             None),
    ("scene_photo",      "纯风景/食物/场景照片",  None),
    ("anime_art",        "动漫人像图",           None),
    ("sketch",           "手绘草稿图",           None),
    ("game_scene",       "游戏场景",             "游戏截图"),
    ("game_character",   "游戏角色图",           "游戏截图"),
    ("phone_text",       "纯文本截图",           "手机截图"),
    ("phone_real",       "含真人照片的截图",      "手机截图"),
    ("phone_news",       "图文新闻/博客页面截图", "手机截图"),
    ("phone_anime",      "含动漫人物的截图",      "手机截图"),
    ("phone_other",      "其他截图",             "手机截图"),
    ("desktop_software", "软件界面",             "电脑窗口截图"),
    ("desktop_browser",  "浏览器",               "电脑窗口截图"),
    ("desktop_other",    "其他",                 "电脑窗口截图"),
    ("meme_animated",    "动图表情包",           None),
    ("meme_static",      "静态表情包",           None),
    ("qrcode",           "二维码",               None),
    ("other",            "其它",                 None),
]

CAT_DESC = {
    "portrait_photo":   "相机/手机真实拍摄的真人照片,不论人物占比大小(人物很小、风景很大的合影/旅游照也算);"
                        "写真/合影/自拍/人景合一照都算;卡通/插画/图标不算",
    "animal_photo":     "相机/手机真实拍摄的动物照片(宠物/野生动物/鸟类/昆虫);仅限真实照片,"
                        "卡通/动漫/表情包风格的动物不算",
    "scene_photo":      "相机/手机真实拍摄的纯风景、食物、物品、建筑、街景等场景照片(画面中没有真人也没有动物主体);"
                        "仅限真实照片,卡通图标/素材图不算",
    "anime_art":        "动漫、插画、游戏CG风格的整幅人物图或壁纸(非表情包)",
    "sketch":           "手绘线稿、草稿、涂鸦、绘画过程稿",
    "game_scene":       "游戏软件截图: 游戏内场景/战斗/地图画面(必须是游戏画面截图,不含真人照片)",
    "game_character":   "游戏软件截图: 角色立绘/换装/属性面板等以角色为主的截图(必须是游戏画面截图;真人cosplay/装扮照不算,归人像照片)",
    "phone_text":       "手机上的纯文本截图: 聊天记录/便签/代码/订单/设置页等",
    "phone_real":       "手机截图,内容包含真人照片(如朋友圈/社交动态/新闻里的真人图)",
    "phone_news":       "手机截图,图文混排的新闻/博客/公众号/文章页面",
    "phone_anime":      "手机截图,内容包含动漫人物(如B站/二次元App界面)",
    "phone_other":      "其他手机截图(无法归入以上手机子类)",
    "desktop_software": "电脑软件窗口截图: 编辑器/IDE/文件管理器/工具软件界面等",
    "desktop_browser":  "电脑浏览器网页截图",
    "desktop_other":    "其他电脑窗口/桌面截图",
    "meme_animated":    "动图表情包(GIF等动图梗图/表情)",
    "meme_static":      "静态表情包(梗图/带字表情图/贴纸);小尺寸卡通图标/表情贴纸/小素材图也算",
    "qrcode":           "二维码/条形码图片",
    "other":            "以上都不属于的图片",
}

GROUP_CODES = {}
for _c, _label, _g in CATEGORIES:
    if _g:
        GROUP_CODES.setdefault(_g, []).append(_c)
CAT_CODES = [c for c, _, _ in CATEGORIES]
CAT_LABEL = {c: label for c, label, _ in CATEGORIES}
TOP_ORDER = []
for _c, _label, _g in CATEGORIES:
    if _g is None:
        TOP_ORDER.append(_c)
GROUP_ORDER = ["游戏截图", "手机截图", "电脑窗口截图"]


# ---------- 通用工具 ----------

def _clipboard_set_files(paths, cut=True):
    """把文件列表放入系统剪贴板(资源管理器可粘贴);cut=True 时粘贴为移动,否则复制。
    用 ctypes 调 Win32 剪贴板 API,免安装 pywin32。"""
    import ctypes
    from ctypes import wintypes

    CF_HDROP = 15
    GMEM_MOVEABLE = 0x0002
    DROPFILES = 20  # DROPFILES 结构大小(pFiles+pt+fNC+fWide)

    class DROPFILES(ctypes.Structure):
        _fields_ = [("pFiles", wintypes.DWORD),
                    ("pt", wintypes.POINT),
                    ("fNC", wintypes.BOOL),
                    ("fWide", wintypes.BOOL)]

    user32 = ctypes.windll.user32
    kernel32 = ctypes.windll.kernel32
    # 64 位下必须声明返回类型,否则指针被截断成 32 位导致空指针
    kernel32.GlobalAlloc.restype = ctypes.c_void_p
    kernel32.GlobalAlloc.argtypes = [ctypes.c_uint, ctypes.c_size_t]
    kernel32.GlobalLock.restype = ctypes.c_void_p
    kernel32.GlobalLock.argtypes = [ctypes.c_void_p]
    kernel32.GlobalUnlock.argtypes = [ctypes.c_void_p]
    kernel32.GlobalFree.argtypes = [ctypes.c_void_p]
    user32.SetClipboardData.argtypes = [ctypes.c_uint, ctypes.c_void_p]
    user32.SetClipboardData.restype = ctypes.c_void_p
    user32.RegisterClipboardFormatW.restype = ctypes.c_uint

    # 双 null 结尾的 UTF-16 文件列表
    files_str = "".join(p + "\0" for p in paths) + "\0"
    files_bytes = files_str.encode("utf-16-le")

    df = DROPFILES()
    df.pFiles = ctypes.sizeof(DROPFILES)
    df.fWide = True
    data = bytes(df) + files_bytes

    hglobal = kernel32.GlobalAlloc(GMEM_MOVEABLE, len(data))
    if not hglobal:
        raise OSError("GlobalAlloc failed")
    ptr = kernel32.GlobalLock(hglobal)
    if not ptr:
        kernel32.GlobalFree(hglobal)
        raise OSError("GlobalLock failed")
    ctypes.memmove(ptr, data, len(data))
    kernel32.GlobalUnlock(hglobal)

    if not user32.OpenClipboard(None):
        kernel32.GlobalFree(hglobal)
        raise OSError("OpenClipboard failed")
    try:
        user32.EmptyClipboard()
        if not user32.SetClipboardData(CF_HDROP, hglobal):
            raise OSError("SetClipboardData failed")
        hglobal = None  # 所有权已转给剪贴板
        if cut:
            # CFSTR_PREFERREDDROPEFFECT: 2=DROPEFFECT_MOVE(粘贴时移动)
            fmt = user32.RegisterClipboardFormatW("Preferred DropEffect")
            h2 = kernel32.GlobalAlloc(GMEM_MOVEABLE, 4)
            p2 = kernel32.GlobalLock(h2)
            ctypes.memmove(p2, (ctypes.c_uint32 * 1)(2), 4)
            kernel32.GlobalUnlock(h2)
            user32.SetClipboardData(fmt, h2)
    finally:
        user32.CloseClipboard()
        if hglobal:
            kernel32.GlobalFree(hglobal)

def open_best_image(path):
    """打开图片并选最大的图(真图)。
    相机 RAW/TIFF 常把真图藏在 SubIFD 里,IFD0 只是缩略图(160×120)。
    真图 SubIFD 常是 14-bit CFA/Bayer 传感器数据(PIL 无法解码),
    但内嵌 JPEGInterchangeFormat(tag 513) 存了完整 JPEG——提取它打开。"""
    im = Image.open(path)
    if im.format == "TIFF":
        try:
            best = _open_best_tiff(path)
            if best is not None:
                im = best
        except Exception:
            pass
    return im


def _open_best_tiff(path):
    """解析TIFF所有IFD/SubIFD, 优先取内嵌JPEG(相机RAW的CFA数据无法直接解码,
    查看器实际显示的是内嵌JPEG),次选可解码的最大IFD。"""
    with open(path, "rb") as f:
        data = f.read()
    bo = ">" if data[:2] == b"MM" else "<" if data[:2] == b"II" else None
    if bo is None:
        return None

    best_jpeg = None  # (pixel_area, image)

    def read_ifd(offset, depth=0):
        nonlocal best_jpeg
        if offset <= 0 or offset >= len(data) or depth > 5:
            return
        try:
            n = struct.unpack(bo + "H", data[offset:offset + 2])[0]
            if n > 200:
                return
            tags = {}
            for i in range(n):
                eo = offset + 2 + i * 12
                tag = struct.unpack(bo + "H", data[eo:eo + 2])[0]
                typ = struct.unpack(bo + "H", data[eo + 2:eo + 4])[0]
                cnt = struct.unpack(bo + "I", data[eo + 4:eo + 8])[0]
                val_off = struct.unpack(bo + "I", data[eo + 8:eo + 12])[0]
                tags[tag] = (typ, cnt, val_off)
            # JPEGInterchangeFormat (513) + Length (514) = 内嵌JPEG
            if 513 in tags and 514 in tags:
                joff = tags[513][2]
                jlen = tags[514][2]
                if joff > 0 and jlen > 1000 and joff + jlen <= len(data):
                    try:
                        img = Image.open(io.BytesIO(data[joff:joff + jlen]))
                        img.load()
                        area = img.size[0] * img.size[1]
                        if best_jpeg is None or area > best_jpeg[0]:
                            best_jpeg = (area, img)
                    except Exception:
                        pass
            # SubIFDs (330)
            if 330 in tags:
                typ, cnt, val_off = tags[330]
                if cnt == 1:
                    read_ifd(val_off, depth + 1)
                else:
                    offs = struct.unpack(bo + "I" * cnt,
                                         data[val_off:val_off + cnt * 4])
                    for o in offs:
                        read_ifd(o, depth + 1)
            # next IFD
            next_off = struct.unpack(bo + "I",
                                     data[offset + 2 + n * 12:
                                          offset + 2 + n * 12 + 4])[0]
            if next_off > 0:
                read_ifd(next_off, depth + 1)
        except Exception:
            pass

    ifd0 = struct.unpack(bo + "I", data[4:8])[0]
    read_ifd(ifd0)
    return best_jpeg[1] if best_jpeg else None


def fmt_size(nbytes):
    """kB/MB/GB 自动适应。"""
    if nbytes >= 1024 * 1024 * 1024:
        return "%.2f GB" % (nbytes / 1024.0 / 1024.0 / 1024.0)
    if nbytes >= 1024 * 1024:
        return "%.1f MB" % (nbytes / 1024.0 / 1024.0)
    return "%d kB" % max(1, round(nbytes / 1024.0))


def disp_pad(s, width):
    """按显示宽度右补空格对齐(CJK 字符占 2 格)。"""
    w = sum(2 if ord(c) > 0x2E80 else 1 for c in s)
    return s + " " * max(1, width - w)


def fmt_secs(secs):
    """秒数转人性化文本: 45秒 / 3分10秒 / 1小时23分。"""
    secs = int(secs)
    if secs < 60:
        return "%d秒" % secs
    if secs < 3600:
        return "%d分%d秒" % (secs // 60, secs % 60)
    return "%d小时%d分" % (secs // 3600, (secs % 3600) // 60)


def fmt_mtime(ts):
    return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M")


def make_rgb_on_white(img):
    """带透明通道的图先合成到白底再转 RGB,避免透明变黑。"""
    if img.mode in ("P", "RGBA", "LA") or "transparency" in img.info:
        img = img.convert("RGBA")
        bg = Image.new("RGB", img.size, (255, 255, 255))
        bg.paste(img, mask=img.split()[3])
        return bg
    return img.convert("RGB")


def ext_mismatch(name, fmt):
    """扩展名与实际格式是否不符(如 .jpg 实为 PNG)。"""
    ext = os.path.splitext(name)[1].lower().lstrip(".")
    aliases = {"jpeg": "jpg", "jpe": "jpg", "tif": "tiff", "mpo": "jpg"}
    ext = aliases.get(ext, ext)
    fmt = (fmt or "").lower()
    fmt = aliases.get(fmt, fmt)
    return bool(ext) and ext != fmt


def img_to_data_url(img):
    buf = io.BytesIO()
    img.save(buf, format="JPEG", quality=LLM_JPEG_QUALITY)
    return "data:image/jpeg;base64," + base64.b64encode(buf.getvalue()).decode("ascii")


def split_for_llm(img):
    """普通图返回 [img];超长/超宽图(长宽比>=3)切成 3 片返回,便于看清文本内容。"""
    w, h = img.size
    if max(w, h) / float(max(1, min(w, h))) < 3:
        return [img]
    parts = []
    if h > w:
        step = h // 3
        for i in range(3):
            y0 = max(0, i * step - int(step * 0.05))
            y1 = h if i == 2 else min(h, (i + 1) * step + int(step * 0.05))
            parts.append(img.crop((0, y0, w, y1)))
    else:
        step = w // 3
        for i in range(3):
            x0 = max(0, i * step - int(step * 0.05))
            x1 = w if i == 2 else min(w, (i + 1) * step + int(step * 0.05))
            parts.append(img.crop((x0, 0, x1, h)))
    return parts


def resize_for_llm(img):
    img = ImageOps.exif_transpose(img)
    img = make_rgb_on_white(img)
    if max(img.size) > LLM_MAX_SIDE:
        scale = LLM_MAX_SIDE / float(max(img.size))
        img = img.resize((max(1, int(img.size[0] * scale)),
                          max(1, int(img.size[1] * scale))), RESAMPLE_LANCZOS)
    return img


def make_thumb(path, box=THUMB_BOX):
    """生成小缩略图(PIL);只读原文件。
    JPEG 大图用 draft 低分辨率解码,内存占用从几十MB降到几MB。"""
    im = open_best_image(path)
    if im.format == "JPEG":
        try:
            im.draft("RGB", (box * 2, box * 2))  # 解码前降采样,大幅省内存
        except Exception:
            pass
    im = ImageOps.exif_transpose(im)
    im = make_rgb_on_white(im)
    im.thumbnail((box, box), RESAMPLE_LANCZOS)
    return im.copy()


def exif_summary(im):
    """从已打开的图像提取 EXIF 摘要;只显示值不显示标签,分两行;无 EXIF 返回空串。
    第一行: f/2.8 1/160s ISO400 +0.7eV   第二行: 35mm/52mm 强制闪光"""
    try:
        exif = im.getexif()
    except Exception:
        return ""
    if not exif:
        return ""
    try:
        from PIL.ExifTags import TAGS
        tags = {}
        for k, v in exif.items():
            tags[TAGS.get(k, k)] = v
        # 曝光参数多存于 Exif 子 IFD,需额外读取合并
        try:
            sub = exif.get_ifd(0x8769)
            for k, v in sub.items():
                name = TAGS.get(k, k)
                if name not in tags or tags.get(name) in (None, ""):
                    tags[name] = v
        except Exception:
            pass
    except Exception:
        return ""

    def clean(v):
        return str(v).strip().strip("\x00").strip()

    def fnum(v):
        """数值转紧凑字符串: 2.8->'2.8', 1.0->'1', 0.333->'0.33'"""
        f = float(v)
        if abs(f - round(f)) < 0.001:
            return "%d" % round(f)
        return ("%.2f" % f).rstrip("0").rstrip(".")

    line1 = []
    # 光圈
    v = tags.get("FNumber")
    if v is not None:
        try:
            line1.append("f/%s" % fnum(v))
        except Exception:
            pass
    # 快门速度(>=1s 显示为 2.5s,否则显示 1/160s)
    v = tags.get("ExposureTime")
    if v is not None:
        try:
            f = float(v)
            if f >= 1:
                line1.append("%ss" % fnum(f))
            else:
                line1.append("1/%ss" % round(1.0 / f))
        except Exception:
            pass
    # ISO
    v = tags.get("ISOSpeedRatings")
    if v is None:
        v = tags.get("PhotographicSensitivity")
    if v is not None:
        try:
            line1.append("ISO%s" % int(v))
        except Exception:
            pass
    # 曝光补偿 (+0.7eV)
    v = tags.get("ExposureCompensation")
    if v is None:
        v = tags.get("ExposureBiasValue")
    if v is not None:
        try:
            f = float(v)
            if abs(f) > 0.001:
                line1.append("%+.1feV" % f)
        except Exception:
            pass

    line2 = []
    # 焦距/35mm等效焦距 (35mm/52mm)
    fl = tags.get("FocalLength")
    fl35 = tags.get("FocalLengthIn35mmFilm")
    seg = []
    if fl is not None:
        try:
            seg.append("%smm" % fnum(fl))
        except Exception:
            pass
    if fl35 is not None:
        try:
            seg.append("%smm" % fnum(fl35))
        except Exception:
            pass
    if seg:
        line2.append("/".join(seg))
    # 闪光灯
    v = tags.get("Flash")
    if v is not None:
        try:
            fv = int(v)
            if fv & 0x01:
                mode = (fv >> 3) & 0x03
                line2.append({1: "强制闪光", 3: "自动闪光"}.get(mode, "闪光"))
            else:
                mode = (fv >> 3) & 0x03
                line2.append({2: "禁止闪光", 3: "自动未闪"}.get(mode, "未闪光"))
        except Exception:
            pass

    out = []
    cam = " ".join(x for x in (clean(tags.get("Make", "")),
                               clean(tags.get("Model", ""))) if x)
    if cam:
        out.append(cam)
    dt = clean(tags.get("DateTimeOriginal") or tags.get("DateTime") or "")
    if dt:
        out.append(dt)
    if line1:
        out.append(" ".join(line1))
    if line2:
        out.append(" ".join(line2))
    return "\n".join(out)


def read_exif_summary(path):
    try:
        with Image.open(path) as im:
            return exif_summary(im)
    except Exception:
        return ""


def strip_fence(text):
    text = (text or "").strip()
    if text.startswith("```"):
        lines = text.splitlines()
        if lines and lines[0].strip().startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip().startswith("```"):
            lines = lines[:-1]
        text = "\n".join(lines).strip()
    return text


# ---------- 数据项 ----------

class ImageItem(object):
    __slots__ = ("path", "name", "size", "mtime", "w", "h", "fmt", "animated",
                 "cats", "game", "photo", "checked", "status", "exif",
                 "gone", "changed", "backup", "protected")

    def __init__(self, path, size, mtime, w, h, fmt, animated):
        self.path = path
        self.name = os.path.basename(path)
        self.size = size
        self.mtime = mtime
        self.w = w
        self.h = h
        self.fmt = fmt
        self.animated = animated
        self.cats = []       # 类别代码列表(多标签),空=待识别
        self.game = ""       # 游戏名(游戏截图时)
        self.photo = None    # ImageTk.PhotoImage 缓存(带 LRU 上限)
        self.checked = False # 勾选状态(普通 bool,不占 Tk 资源)
        self.status = ""
        self.exif = ""       # EXIF 摘要(扫描时提取,悬浮提示用)
        self.gone = False    # 文件已被外部删除
        self.changed = False # 文件已被外部修改(属性已重新读取)
        self.backup = None   # 本程序压缩过的备份路径(可恢复原图)
        self.protected = False  # 保护标记: 受保护图片禁止删除/压缩/剪切

    @property
    def is_big(self):
        return self.size > BIG_BYTES and self.fmt != "GIF"

    @property
    def is_big_gif(self):
        return self.size > BIG_BYTES and self.fmt == "GIF"


# ---------- 悬浮提示(EXIF) ----------

class HoverTip(object):
    """鼠标悬浮在控件上时显示小窗提示;text_func() 返回提示文本(空则不显示)。"""

    def __init__(self, widget, text_func, delay=400):
        self.widget = widget
        self.text_func = text_func
        self.delay = delay
        self._after_id = None
        self._tip = None
        widget.bind("<Enter>", self._schedule)
        widget.bind("<Leave>", self._hide)
        widget.bind("<ButtonPress>", self._hide)

    def _schedule(self, _e):
        self._cancel()
        self._after_id = self.widget.after(self.delay, self._show)

    def _cancel(self):
        if self._after_id is not None:
            self.widget.after_cancel(self._after_id)
            self._after_id = None

    def _show(self):
        self._after_id = None
        try:
            text = self.text_func()
        except Exception:
            text = ""
        if not text:
            return
        tip = tk.Toplevel(self.widget)
        tip.wm_overrideredirect(True)
        x = self.widget.winfo_pointerx() + 14
        y = self.widget.winfo_pointery() + 10
        tip.wm_geometry("+%d+%d" % (x, y))
        lbl = tk.Label(tip, text=text, justify="left", background="#ffffe0",
                       relief="solid", borderwidth=1,
                       font=("Microsoft YaHei UI", 8), padx=6, pady=4)
        lbl.pack()
        self._tip = tip

    def _hide(self, _e=None):
        self._cancel()
        if self._tip is not None:
            try:
                self._tip.destroy()
            except Exception:
                pass
            self._tip = None


# ---------- LLM 分类 ----------

class LlmError(Exception):
    pass


def llm_request(base_url, messages, response_format, max_tokens=LLM_MAX_TOKENS):
    url = base_url.rstrip("/") + "/chat/completions"
    payload = {"model": MODEL, "messages": messages,
               "temperature": 0, "max_tokens": max_tokens,
               "reasoning_effort": "none"}  # 分类任务关闭思考,速度翻倍
    if response_format is not None:
        payload["response_format"] = response_format
    req = urllib.request.Request(
        url, data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json",
                 "Authorization": "Bearer " + API_KEY})
    with urllib.request.urlopen(req, timeout=300) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    msg = data["choices"][0]["message"]
    # 思考模型: 正文可能在 content 或 reasoning_content
    text = msg.get("content") or msg.get("reasoning_content") or ""
    finish = data["choices"][0].get("finish_reason")
    return text, finish


def response_format_variants(n):
    codes = CAT_CODES
    return [
        ("json_schema", {"type": "json_schema", "json_schema": {
            "name": "image_classify",
            "strict": True,
            "schema": {
                "type": "object",
                "properties": {"results": {"type": "array", "items": {
                    "type": "object",
                    "properties": {
                        "id": {"type": "integer", "minimum": 1, "maximum": n},
                        "categories": {"type": "array",
                                       "items": {"type": "string", "enum": codes}},
                        "game": {"type": "string"},
                    },
                    "required": ["id", "categories", "game"],
                    "additionalProperties": False,
                }}},
                "required": ["results"],
                "additionalProperties": False,
            },
        }}),
        ("json_object", {"type": "json_object"}),
        ("none", None),
    ]


def parse_results(raw, n):
    """解析 {"results":[{"id","categories","game"}...]};失败返回 None。"""
    text = strip_fence(raw)
    obj = None
    try:
        obj = json.loads(text)
    except Exception:
        m = re.search(r"\{.*\}", text, re.S)
        if m:
            try:
                obj = json.loads(m.group(0))
            except Exception:
                obj = None
    if not isinstance(obj, dict):
        return None
    results = obj.get("results")
    if not isinstance(results, list):
        return None
    picked = {}
    for r in results:
        if not isinstance(r, dict):
            continue
        try:
            i = int(r.get("id"))
        except (TypeError, ValueError):
            continue
        if not (1 <= i <= n) or i in picked:
            continue
        # 兼容多类别 categories 数组与旧单类别 category 写法
        cats_raw = r.get("categories")
        if cats_raw is None and "category" in r:
            cats_raw = [r.get("category")]
        if not isinstance(cats_raw, list):
            cats_raw = []
        cats = []
        for c in cats_raw:
            if isinstance(c, str) and c in CAT_LABEL and c not in cats:
                cats.append(c)
        if not cats:
            cats = ["other"]
        game = r.get("game") or ""
        if not isinstance(game, str):
            game = str(game)
        picked[i] = (cats, game.strip()[:40])
    return picked if picked else None


def build_prompt(items, plans):
    """items[i] 对应 plans[i] = [PIL 切片...]"""
    n = len(items)
    lines = [
        "以下 %d 个待分类项目。每个项目含一张或多张图片;多张时是同一张超长/超宽截图"
        "的切片(按顺序拼接成完整图),请综合全部切片判断。" % n,
        "请为每个项目找出【所有】符合的类别代码(可多选,必须从下列清单选,不许自造;"
        "都不属于用 other):",
    ]
    for code in CATEGORIES:
        code_id = code[0]
        lines.append("- %s: %s" % (code_id, CAT_DESC[code_id]))
    lines.append("注意:")
    lines.append("1. 特别长/特别宽的截图多为手机长截图(大量文本)或电脑横向窗口截图,请仔细看内容判断子类。")
    lines.append("2. 游戏画面选 game_scene/game_character 并尽量给出 game(游戏名称,识别不出填空)。")
    lines.append("3. 每个项目必须输出一条结果,id 为项目编号;categories 列出全部符合的类别(1~3个)。")
    lines.append("4. animal_photo 仅限真实拍摄的动物照片;卡通/动漫/表情包风格的动物图选 anime_art 或 meme_static,不要选 animal_photo。")
    lines.append("5. game_scene/game_character 仅限游戏软件的画面截图;真人 cosplay/古装/制服/装扮照一律算 portrait_photo,不是游戏截图。")
    lines.append("6. 真人/动物/风景照片类别(portrait_photo/animal_photo/scene_photo)仅限相机手机实拍;小尺寸卡通图标/贴纸/小素材图选 meme_static,不要选照片类。")
    lines.append('输出 JSON(只输出 JSON): {"results":[{"id":1,"categories":["类别代码"],"game":"游戏名或空"},...]}')
    content = [{"type": "text", "text": "\n".join(lines)}]
    for i, item in enumerate(items, 1):
        hints = []
        if max(item.w, item.h) <= 128:
            hints.append("小图%d x%d,是图标/贴纸,不是照片" % (item.w, item.h))
        if item.animated:
            hints.append("动图")
        if len(plans[i - 1]) > 1:
            hints.append("超长/超宽图,%d张切片按顺序" % len(plans[i - 1]))
        tag = ("(%s)" % ",".join(hints)) if hints else ""
        content.append({"type": "text", "text": "项目 %d%s:" % (i, tag)})
        for part in plans[i - 1]:
            content.append({"type": "image_url", "image_url": {"url": img_to_data_url(part)}})
    return [
        {"role": "system", "content": "只输出 JSON。"},
        {"role": "user", "content": content},
    ]


def prepare_item(it):
    """预处理阶段: 解码/切片/缩图/编码,返回 plans(切片图列表)或 None。"""
    try:
        with open_best_image(it.path) as im:
            im.load()
            parts = split_for_llm(im)
            return [resize_for_llm(p) for p in parts]
    except Exception:
        return None


def classify_batch(base_url, items, preps=None):
    """对一批项目分类,返回 {index: (cats列表, game)};index 从 0 计。
    preps: 流水线预读结果 [plans|None],省去发送前的解码/缩图时间。"""
    if preps is None:
        preps = [prepare_item(it) for it in items]
    live = []  # (原索引, item, plans)
    for idx, (it, pl) in enumerate(zip(items, preps)):
        if pl is None:
            continue
        live.append((idx, it, pl))
    if not live:
        raise LlmError("没有可读取的图片")
    n = len(live)
    messages = build_prompt([it for _, it, _ in live], [pl for _, _, pl in live])

    last_err = None
    for attempt in range(1, MAX_TRIES + 1):
        for rf_name, rf in response_format_variants(n):
            try:
                raw, finish = llm_request(base_url, messages, rf)
            except Exception as e:
                last_err = e
                continue
            picked = parse_results(raw, n)
            if picked is not None:
                out = {}
                for j, (orig_i, it, _pl) in enumerate(live, 1):
                    cats, game = picked.get(j, (["other"], ""))
                    # 纠正: 动图不可能是"静态"表情包
                    if it.animated and "meme_static" in cats:
                        cats = [c for c in cats if c != "meme_static"]
                        if "meme_animated" not in cats:
                            cats.append("meme_animated")
                    # 纠正: 小图标(≤128px)不属于照片类(人/动物/风景),移入表情包
                    if max(it.w, it.h) <= 128:
                        photo = {"portrait_photo", "animal_photo", "scene_photo"}
                        if photo & set(cats):
                            cats = [c for c in cats if c not in photo]
                            tag = "meme_animated" if it.animated else "meme_static"
                            if tag not in cats:
                                cats.append(tag)
                    if not cats:
                        cats = ["other"]
                    out[orig_i] = (cats, game)
                return out
            last_err = LlmError("回复无法解析(finish=%s)" % finish)
            if finish == "length":
                break  # 截断,重试整个轮次
    raise LlmError(str(last_err) if last_err else "分类失败")


# ---------- 缩略图视图(仿资源管理器大图标) ----------

class ThumbView(ttk.Frame):
    def __init__(self, parent, on_check, on_open, on_thumb):
        ttk.Frame.__init__(self, parent)
        self.on_check = on_check
        self.on_open = on_open
        self.on_thumb = on_thumb
        self.canvas = tk.Canvas(self, highlightthickness=0, bg="#f5f5f5")
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.vsb.pack(side="right", fill="y")
        self.inner = ttk.Frame(self.canvas)
        self.win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>", self._on_inner)
        self.canvas.bind("<Configure>", self._on_canvas)
        # 滚轮绑全应用,但在回调里用事件源控件(e.widget)沿 master 链上溯判断
        # 是否属于本画布(纯Python属性遍历,无系统调用,比winfo_containing快得多)
        self.canvas.bind_all("<MouseWheel>", self._on_wheel)
        self.items = []
        self.cells = {}       # id(item) -> {"img": 标签, "info": 信息标签, ...}
        self.thumb_box = THUMB_BOX
        self._resize_job = None
        self._placeholder = None
        self._build_token = 0      # 分片构建代际(新重建作废旧链)
        self._build_on_done = None # 构建完成回调(关闭加载小窗)
        self._build_pos = 0        # 分片构建进度
        self._restore_frac = 0.0   # 重建前的滚动位置(完成后恢复,刷新不跳顶)
        self._cols = 1
        # 拖动框选状态
        self._band_start = None    # (x, y) 按下起点(屏幕绝对坐标)
        self._band_win = None      # 虚框悬浮窗(置顶,永远浮在缩略图之上)
        self._band_moved = False   # 是否移动过(区分单击切换 vs 拖动框选)
        self._band_cell_item = None  # 按下时所在的图片项(缩略图/信息区单击切换用)
        self.canvas.bind("<Button-1>", lambda e: self._band_press(e, None))
        self.canvas.bind("<B1-Motion>", self._band_drag)
        self.canvas.bind("<ButtonRelease-1>", self._band_release)
        # 格子空隙区(内框背景)也能起框选;缩略图/信息区在 _build_cell 里单独绑
        self.inner.bind("<Button-1>", lambda e: self._band_press(e, None))
        self.inner.bind("<B1-Motion>", self._band_drag)
        self.inner.bind("<ButtonRelease-1>", self._band_release)

    def _on_inner(self, _e):
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _on_canvas(self, e):
        # 滚动条出现/消失引起的十几像素宽度变化不触发重建(否则加载中列布局整体右移一次);
        # 真正的窗口缩放宽度变化大,正常触发
        if abs((getattr(self, "_last_canvas_w", 0)) - e.width) < 30:
            self._last_canvas_w = e.width
            return
        self._last_canvas_w = e.width
        if self._resize_job:
            self.after_cancel(self._resize_job)
        self._resize_job = self.after(200, lambda: self.rebuild(width=e.width))

    def _on_wheel(self, e):
        """画布区域滚动: 从事件源控件沿 master 链上溯找画布归属。
        e.widget 是滚轮下的控件本身(格子/缩略图/文字都是画布子孙),
        纯 Python 属性遍历,无系统调用;左侧树/按钮/弹窗的控件上溯不到画布,不触发。"""
        w = e.widget
        while w is not None:
            if w is self.canvas or w is self.inner:
                self.canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")
                return
            w = getattr(w, "master", None)

    # ---------- 拖动框选(任意空隙拖出矩形批量选中) ----------

    def _band_xy(self, x_root, y_root):
        """屏幕绝对坐标 -> 画布滚动区坐标(仅用于绘制虚框位置,几何判定用屏幕坐标)。"""
        cx = self.canvas.winfo_rootx()
        cy = self.canvas.winfo_rooty()
        return (self.canvas.canvasx(x_root - cx),
                self.canvas.canvasy(y_root - cy))

    def _band_show(self, x0, y0, x1, y1):
        """显示/更新虚框悬浮窗(置顶无边框,永远浮在缩略图之上,直观可见)。"""
        lo_x, hi_x = min(x0, x1), max(x0, x1)
        lo_y, hi_y = min(y0, y1), max(y0, y1)
        w, h = max(1, hi_x - lo_x), max(1, hi_y - lo_y)
        if self._band_win is None:
            win = tk.Toplevel(self)
            win.overrideredirect(True)      # 无标题边框
            win.attributes("-topmost", True)  # 置顶,盖过缩略图控件
            try:
                win.attributes("-transparentcolor", "#010203")  # 内部透明只留边框
            except Exception:
                pass
            body = tk.Frame(win, bg="#010203", highlightthickness=2,
                            highlightbackground="#2f6fed",
                            highlightcolor="#2f6fed")
            body.pack(fill="both", expand=True)
            self._band_win = win
        self._band_win.geometry("%dx%d+%d+%d" % (w, h, lo_x, lo_y))
        self._band_win.lift()

    def _band_hide(self):
        if self._band_win is not None:
            try:
                self._band_win.destroy()
            except Exception:
                pass
            self._band_win = None

    def _band_press(self, e, cell_item=None):
        """按下起框。cell_item 非 None 时来自缩略图/信息区,单击=切换、拖动=框选。
        几何一律用屏幕绝对坐标(x_root/y_root),避免 canvas 滚动坐标与格子坐标错配。"""
        try:
            self._band_start = (e.x_root, e.y_root)
            self._band_moved = False
            self._band_cell_item = cell_item
        except Exception:
            self._band_start = None
            self._band_cell_item = None

    def _band_drag(self, e):
        if self._band_start is None:
            return
        x0, y0 = self._band_start
        if abs(e.x_root - x0) > 4 or abs(e.y_root - y0) > 4:
            self._band_moved = True  # 移动过 = 拖动框选(而非单击切换)
            self._band_show(x0, y0, e.x_root, e.y_root)

    def _band_release(self, e):
        if self._band_start is None:
            return
        try:
            x0, y0 = self._band_start
            x1, y1 = e.x_root, e.y_root  # 屏幕绝对坐标比较
            item = self._band_cell_item
            moved = self._band_moved or abs(x1 - x0) >= 5 or abs(y1 - y0) >= 5
            self._band_start = None
            self._band_cell_item = None
            self._band_moved = False
            self._band_hide()
            if not moved:
                # 未移动 = 单击: 从缩略图/信息区按下则切换勾选
                if item is not None:
                    self._toggle_item(item)
                return
            # 移动过 = 拖动框选(格子中心屏幕坐标命中即选中)
            lo_x, hi_x = min(x0, x1), max(x0, x1)
            lo_y, hi_y = min(y0, y1), max(y0, y1)
            for it in self.items:
                cell = self.cells.get(id(it))
                if not cell:
                    continue
                f = cell["frame"]
                f.update_idletasks()
                cx = f.winfo_rootx() + f.winfo_width() / 2
                cy = f.winfo_rooty() + f.winfo_height() / 2
                if lo_x <= cx <= hi_x and lo_y <= cy <= hi_y:
                    it.checked = True
                    cell["cb"].set(True)
                    self._set_cell_bg(it, cell)
            self.on_check()
        except Exception:
            self._band_start = None
            self._band_cell_item = None
            self._band_hide()

    def _toggle_item(self, item):
        item.checked = not item.checked
        cell = self.cells.get(id(item))
        if cell:
            cell["cb"].set(item.checked)  # 同步复选框显示
            self._set_cell_bg(item, cell)
        self.on_check()

    def _wire_band(self, widget, cell_item=None):
        """按下起框 + 拖动/释放统一绑到控件(框选拖过缩略图也连续)。
        cell_item 非 None 时(缩略图/信息区)按下记为待切换项: 单击切换/拖动框选。
        cell_item 为 None 时(空隙区)按下只起框,不切换。"""
        widget.bind("<Button-1>",
                    lambda e, it=cell_item: self._band_press(e, it))
        widget.bind("<B1-Motion>", self._band_drag)
        widget.bind("<ButtonRelease-1>", self._band_release)

    def set_items(self, items, on_done=None, keep_scroll=True):
        self.items = list(items)
        self.rebuild(on_done=on_done, keep_scroll=keep_scroll)

    def set_thumb_size(self, size):
        """切换缩略图显示尺寸并重建格子。"""
        self.thumb_box = size
        self._placeholder = None  # 占位图按新尺寸重建
        self.rebuild()

    def refresh_item(self, item):
        cell = self.cells.get(id(item))
        if cell:
            self._fill_cell(item, cell)

    def update_texts(self):
        """识别中轻量刷新: 只更新当前页格子的文字(分类/状态),不销毁重建控件。
        十几万张时每2秒重建300格子(约1200个Tk控件)是界面卡顿主因之一。"""
        for it in self.items:
            cell = self.cells.get(id(it))
            if cell:
                self._fill_cell(it, cell)

    def rebuild(self, width=None, on_done=None, keep_scroll=True):
        """分片异步构建格子: 每次事件循环建一批,主线程永不阻塞(防未响应)。"""
        # 顶替未完成的构建时,旧的完成回调必须先触发(如关闭加载小窗),否则小窗永挂
        if self._build_on_done is not None:
            try:
                self._build_on_done()
            except Exception:
                pass
            self._build_on_done = None
        # 记录当前滚动位置(比例),重建完成后恢复——扫描/识别刷新不再跳回顶部。
        # keep_scroll=False 用于切换分类/排序/缩略图大小(应回顶部,否则新内容
        # 比旧位置短时页面停在空白区)
        if keep_scroll:
            try:
                self._restore_frac = self.canvas.yview()[0]
            except Exception:
                self._restore_frac = 0.0
        else:
            self._restore_frac = 0.0
        self._build_token += 1  # 旧的分片链全部作废
        token = self._build_token
        self._build_on_done = on_done
        for child in self.inner.winfo_children():
            child.destroy()
        self.cells.clear()
        if self._placeholder is None:
            self._placeholder = ImageTk.PhotoImage(
                Image.new("RGB", (self.thumb_box, self.thumb_box), (224, 224, 224)))
        if width is None:
            width = self.canvas.winfo_width() or 900
        # 紧凑排列: 格子宽度贴合缩略图+文字,间距缩小
        cell_w = self.thumb_box + 28
        # 列数按实际占位计算: 每格 = 格宽+左右各3px格子间距(滚动条在画布外,不占宽度)
        self._cols = max(1, (width - 8) // (cell_w + 6))
        self._cell_w = cell_w
        # 固定格子布局: 关闭 grid 自适应并显式设置容器总尺寸——
        # 列宽恒为格宽(防文字撑宽列导致整体右移);
        # 行高最小值只留防塌陷下限,由实际内容撑高(否则每行被撑到估算值,
        # 行底累积大段空白,滚动条按撑高总量显示过长)
        row_h = self.thumb_box + 100  # 初始容器高度估算(构建完成后按实际校准)
        nrows = max(1, (len(self.items) + self._cols - 1) // self._cols)
        self.inner.grid_propagate(False)
        self.inner.configure(width=self._cols * (cell_w + 6),
                             height=nrows * (row_h + 6))
        self.inner.columnconfigure(tuple(range(self._cols)), minsize=cell_w,
                                   weight=0)  # 不允许列被文字撑宽
        self.inner.rowconfigure(tuple(range(nrows)), minsize=24)  # 防塌陷下限
        self._build_pos = 0
        self._build_chunk(token)

    def _build_chunk(self, token):
        """每次建 CELLS_PER_TICK 个格子,余下的排到下一个事件循环。"""
        if token != self._build_token:
            return  # 已被新的重建取代
        end = min(self._build_pos + CELLS_PER_TICK, len(self.items))
        for i in range(self._build_pos, end):
            item = self.items[i]
            frame = tk.Frame(self.inner, padx=1, pady=1)
            frame.grid(row=i // self._cols, column=i % self._cols, sticky="nw",
                       padx=3, pady=3)
            self._build_cell(item, frame)
        self._build_pos = end
        if end < len(self.items):
            self.after(1, lambda: self._build_chunk(token))
        else:
            # 全部构建完成: 用 grid 实际高度校准容器(固定高度是估算值,
            # 文字换行多的格子更高会溢出容器,导致最末行被裁)
            try:
                # 强制重算几何后,直接量所有格子的实际底边(最可靠,
                # 不受 grid_bbox 语义/惰性计算影响)——容器和滚动区精确等于内容
                self.inner.update_idletasks()
                _bottom = 0
                for _c in self.inner.winfo_children():
                    _y = _c.winfo_y() + _c.winfo_height()
                    if _y > _bottom:
                        _bottom = _y
                if _bottom > 100:
                    self.inner.configure(height=_bottom)
                    self.canvas.configure(scrollregion=(0, 0, self.inner.winfo_width(), _bottom))
            except Exception:
                pass
            # 构建完成: 恢复滚动位置(扫描/识别刷新不跳回顶部)。
            # 有完成回调时不恢复(分类切换等场景在回调里显式回顶,防止被覆盖)
            has_cb = self._build_on_done is not None
            if not has_cb:
                frac = getattr(self, "_restore_frac", 0.0)
                if frac:
                    self.after(1, lambda: self.canvas.yview_moveto(frac))
            self._restore_frac = 0.0
            if has_cb:
                cb, self._build_on_done = self._build_on_done, None
                cb()  # 通知构建完成(如关闭加载小窗)

    def _set_cell_bg(self, item, cell):
        """按勾选状态设置格子底色(缩略图+文字整块高亮)。"""
        bg = SEL_BG if item.checked else "#f0f0f0"
        cell["frame"].configure(bg=bg)
        cell["img"].configure(bg=SEL_BG if item.checked else "white")
        cell["info"].configure(bg=bg)
        cell["top"].configure(bg=bg)
        cell["prot"].configure(bg=bg)

    def _build_cell(self, item, frame):
        top = tk.Frame(frame)
        top.pack(anchor="w", fill="x")
        cb_var = tk.BooleanVar(value=item.checked)  # 仅当前页300个,格子销毁即释放

        def _cb_toggle(it=item, v=cb_var, f=frame):
            it.checked = v.get()
            self._set_cell_bg(it, self.cells[id(it)])
            self.on_check()
        ttk.Checkbutton(top, variable=cb_var,
                        command=_cb_toggle).pack(side="left")
        # 受保护标记: 勾选行右上角(缩略图之外),与复选框同行,任何刷新都稳定显示
        prot_lbl = tk.Label(top, text="", fg="red",
                            font=("Microsoft YaHei UI", 8, "bold"))
        prot_lbl.pack(side="right")
        img_lbl = tk.Label(frame, image=self._placeholder, width=self.thumb_box,
                           height=self.thumb_box, bg="white", relief="groove")
        img_lbl.pack(anchor="w", pady=(1, 2))
        info_lbl = tk.Label(frame, text="", anchor="w", justify="left",
                            font=("Microsoft YaHei UI", 7),
                            wraplength=self.thumb_box + 20)
        info_lbl.pack(anchor="w", fill="x")
        cell = {"img": img_lbl, "info": info_lbl, "cb": cb_var,
                "frame": frame, "top": top, "prot": prot_lbl}
        self.cells[id(item)] = cell
        # 全部格子区域都能起/继续拖动框选;缩略图/信息区按下记为待切换项(单击切换/拖动框选)
        self._wire_band(frame)          # 格子边框空隙: 只框选,不切换
        self._wire_band(top)            # 勾选行空白: 只框选,不切换
        self._wire_band(img_lbl, item)  # 缩略图: 单击切换,拖动框选
        self._wire_band(info_lbl, item) # 信息区: 单击切换,拖动框选
        self._fill_cell(item, cell)
        self._set_cell_bg(item, cell)  # 恢复勾选高亮
        if item.photo is None:
            self.on_thumb(item)  # 逐格懒加载缩略图(分页场景只加载当前页)
        # 悬浮显示: 首行文件路径,有 EXIF 时下方追加参数。
        # EXIF 懒加载: 复用记录的图片扫描时未打开文件,悬浮时按需读取(只读头部,几毫秒)
        def tip_text(it=item):
            if not it.exif and not it.gone:
                try:
                    with Image.open(it.path) as im:
                        it.exif = exif_summary(im)
                except Exception:
                    it.exif = ""
            if it.exif:
                return it.path + "\n" + it.exif
            return it.path
        HoverTip(img_lbl, tip_text)
        HoverTip(info_lbl, tip_text)
        # 单击切换已由 _wire_band 处理(释放时没移动=切换,移动=框选);这里只保留双击打开
        # 双击=两次单击互相抵消(两次释放各切换一次,净变化为0),再打开图片
        for widget in (img_lbl, info_lbl):
            widget.bind("<Double-Button-1>",
                        lambda e, it=item: self.on_open(it))
            widget.configure(cursor="hand2")

    def _fill_cell(self, item, cell):
        # 缩略图 + 文件名/长宽+实际格式·大小/修改日期,全部左对齐
        photo = item.photo or self._placeholder
        cell["img"].configure(image=photo)
        cell["img"].image = photo  # 防止 GC 回收
        # 文件名按显示宽度截断(CJK 字符占 2 格),防止文字撑宽格子
        max_units = max(8, self.thumb_box // 6)
        name, units = "", 0
        for ch in item.name:
            w = 2 if ord(ch) > 0x2E80 else 1
            if units + w > max_units - 2:
                name += ".."
                break
            name += ch
            units += w
        fmt = item.fmt or "?"
        if ext_mismatch(item.name, item.fmt):
            fmt = "%s(≠%s)" % (fmt, os.path.splitext(item.name)[1].lstrip("."))
        if item.animated:
            fmt += "(动图)"
        # 长宽和格式大小放在同一行
        lines = [
            name,
            "%d x %d  %s · %s" % (item.w, item.h, fmt, fmt_size(item.size)),
            fmt_mtime(item.mtime),
        ]
        if item.cats:
            lines.append(" / ".join(CAT_LABEL.get(c, c) for c in item.cats))
        if item.game:
            lines.append("[%s]" % item.game)
        if item.gone:
            lines.append("※文件已删除")
        elif item.changed:
            lines.append("※文件已修改")
        cell["info"].configure(text="\n".join(lines))
        # 受保护标记: 直接切换文字(pack布局,任何点击/刷新都稳定显示)
        cell["prot"].configure(text="受保护" if item.protected else "")


# ---------- 主程序 ----------

class App(tk.Tk):
    def __init__(self):
        tk.Tk.__init__(self)
        self.title("%s v%s" % (APP_DESC, APP_VERSION))
        self.geometry("1280x800")
        # 最小窗口: 保证顶部两行工具栏(按钮/排序/缩略图选项)全部完整显示
        self.minsize(1280, 720)
        try:
            self.option_add("*Font", ("Microsoft YaHei UI", 9))
        except Exception:
            pass

        self.items = []
        self.base_url = DEFAULT_BASE_URL
        self.scan_dir = ""
        self.q = queue.Queue()
        self.stop_flag = False
        self.busy = False
        self.page = 0                      # 当前页码(缩略图分页)
        self.opened = {}                   # 双击打开过的文件 path -> (mtime, size),用于检测外部修改/删除
        self.cut_paths = set()             # 已剪切的文件路径(粘贴后原文件消失则从列表移除)
        self.scanning = False              # 是否正在扫描文件夹
        self.pending_scan = False          # 启动时待扫描(直接分析入口用)
        self._tree_refresh_t = 0.0         # 识别中分类树刷新节流时间戳
        self._in_tree_rebuild = False      # 树重建中(屏蔽选择事件,防重入崩溃)
        self._switching = False            # 分类切换处理中(防重入)
        self._last_sel_key = None          # 上次处理过的树选择(过滤树重建回设触发的假切换)
        self._progress_timer = None        # 每分钟进度保存定时器
        self._saving = False               # 进度保存线程运行中(防重入)
        self._resume_results = None        # 待恢复的已识别结果 {path: (cats, game)}
        self._incr_results = None          # 增量扫描记录 {normpath: (s, m, cats, game)}
        self._incr_files = None            # 上次全部文件记录 {normpath: (s, m)}
        self._backup_map = {}              # 已压缩备份记录(跨会话): normpath -> {b,s,m}
        self._protected_paths = None       # 待套用的保护路径列表(启动恢复时加载)
        self._pending_protect = None       # 压缩并保护: 待打保护标记的路径集合
        self._analyzed = 0                 # 已分析数(状态栏显示)
        self._analyze_total = 0            # 分析总数(状态栏显示)
        self._analyzed_base = 0            # 本次分析前已识别数(进度条基线,含恢复的)
        self._analyzed_bytes = 0           # 已分析图片总大小(状态栏显示)
        self._analyze_total_bytes = 0      # 本次分析图片总大小(状态栏显示)
        self._cumulative_secs = 0.0        # 历史累计分析秒数(跨会话,存进度文件)
        self._analyze_start = None         # 本次分析开始时间戳(计算已用/累计)
        self._eta_str = ""                 # 预计剩余时间字符串(状态栏显示)
        self._analysis_thread = None       # 分析线程引用(关闭时等待其退出)
        self._photo_lru = []               # 缩略图缓存 LRU 队列(path 列表,末尾最新)
        self._item_by_path = {}            # path -> ImageItem 索引(缩略图回传 O(1) 查找)
        self._last_status_t = 0.0          # 状态栏刷新节流时间戳
        self._sorted_cache = None          # 排序结果缓存 (mode, rev, 列表)
        self._sort_dirty = True            # 排序缓存失效标志(条目增删/大小变化时置位)
        self.thumb_pool = ThreadPoolExecutor(max_workers=6)  # 缩略图解码线程(每页1000张,2线程太慢)
        self._load_config()
        self._build_ui()
        self._build_tree()
        self.after(100, self._poll)
        self.after(WATCH_INTERVAL, self._watch_opened)
        self._start_progress_timer()   # 每分钟自动保存进度
        self.after(500, self._offer_resume)  # 启动时询问是否恢复上次进度
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        # Tk 回调异常全局记录: 窗口版 stderr 不可见,曾因静默 NameError 卡死无法排查
        self.report_callback_exception = self._tk_exception

    def _tk_exception(self, exc, val, tb):
        """Tk 事件回调异常: 记入日志(带完整堆栈),不再静默吞掉。"""
        import traceback
        self._log("!!! UI回调异常: %s: %s" % (exc.__name__, val))
        self._log("".join(traceback.format_exception(exc, val, tb)))

    # ---------- 配置 ----------

    def _load_config(self):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                cfg = json.load(f)
            self.base_url = cfg.get("base_url") or DEFAULT_BASE_URL
            self.scan_dir = cfg.get("scan_dir") or ""
            self._cumulative_secs = float(cfg.get("total_secs") or 0.0)
        except Exception:
            pass

    def _save_config(self):
        try:
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump({"base_url": self.base_url, "scan_dir": self.scan_dir,
                           "total_secs": round(self._cumulative_secs, 1)},
                          f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    # ---------- 日志 / 进度(崩溃恢复) ----------

    def _log(self, msg):
        """追加一行运行日志到程序目录(带时间戳)。日志包含识别记录,绝不自动删除,
        超过64MB仅提醒一次(识别结果已同时存进度文件,日志只是留痕)。"""
        try:
            try:
                if (not getattr(self, "_log_big_warned", False)
                        and os.path.getsize(LOG_PATH) > 64 * 1024 * 1024):
                    self._log_big_warned = True
                    msg = "[警告] 日志已超64MB,不再自动提醒;如需清理请手动处理(识别结果已存进度文件)" + msg
            except OSError:
                pass
            with open(LOG_PATH, "a", encoding="utf-8") as f:
                f.write("[%s] %s\n" % (datetime.now().strftime("%Y-%m-%d %H:%M:%S"), msg))
        except Exception:
            pass

    def _save_progress(self):
        """把扫描目录和已识别结果写入进度文件(后台线程调用,不卡界面)。"""
        items = list(self.items)  # 快照: 防止遍历时UI线程增删导致出错
        results = []
        for it in items:
            if it.cats:
                results.append({"p": it.path, "c": it.cats, "g": it.game})
        # 全部扫描文件的 大小/修改时间/宽高/格式: 增量扫描与复用(免重复打开文件)
        files = [{"p": it.path, "s": it.size, "m": it.mtime,
                  "w": it.w, "h": it.h, "f": it.fmt, "a": 1 if it.animated else 0}
                 for it in items]
        # 已压缩备份记录: 重启后识别"已压缩"状态(防重复压缩/支持恢复)
        backups = {}
        for it in items:
            if it.backup:
                backups[it.path] = {"b": it.backup, "s": it.size, "m": it.mtime}
        # 保护记录: 重启后保留"受保护"状态
        protected = [it.path for it in items if it.protected]
        try:
            tmp = PROGRESS_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"scan_dir": self.scan_dir,
                           "saved_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                           "total": len(self.items),
                           "analyzed": len(results),
                           "results": results,
                           "files": files,
                           "backups": backups,
                           "protected": protected}, f, ensure_ascii=False)
            os.replace(tmp, PROGRESS_PATH)  # 原子替换,防写一半崩溃损坏
            # 同步内存映射(与文件一致,新压缩的在下次扫描时也能套用)
            self._backup_map = {os.path.normpath(p): v for p, v in backups.items()}
            self._log("进度已保存: 已识别 %d / 共 %d 张" % (len(results), len(self.items)))
        except Exception as e:
            self._log("进度保存失败: %s" % e)

    def _load_progress(self):
        """读取进度文件;无/损坏返回 None。"""
        try:
            with open(PROGRESS_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return None

    def _save_progress_async(self):
        """后台线程立即保存进度(防重入)。
        关键: 识别线程每分钟直接触发,不依赖UI线程定时器——
        曾因UI冻结定时器饿死,02:08-08:48识别的6.1万条只在内存,强制退出全丢。"""
        if not self.items or self._saving:
            return
        self._saving = True

        def _run():
            try:
                self._save_progress()
            finally:
                self._saving = False

        threading.Thread(target=_run, daemon=True).start()

    def _start_progress_timer(self):
        """每分钟定时保存一次进度。"""
        if self._progress_timer is not None:
            self.after_cancel(self._progress_timer)
        self._progress_timer = self.after(LOG_INTERVAL_MS, self._progress_tick)

    def _progress_tick(self):
        self._progress_timer = None
        self._save_progress_async()  # 有数据才保存(_save_progress_async 内部判断)
        self._start_progress_timer()

    def _offer_resume(self):
        """启动时读取进度,询问用户是否继续上次扫描分析。"""
        prog = self._load_progress()
        if not prog or not prog.get("results"):
            return
        n_done = len(prog["results"])
        n_total = prog.get("total", n_done)
        saved_at = prog.get("saved_at", "?")
        if not messagebox.askyesno(
                "发现上次进度",
                "上次任务未完成(保存于 %s):\n\n"
                "目录: %s\n已识别 %d / %d 张\n\n"
                "是否恢复进度继续分析?\n"
                "(否=重新开始,进度将被清空)" % (saved_at, prog.get("scan_dir", "?"),
                                          n_done, n_total)):
            try:
                os.remove(PROGRESS_PATH)
            except OSError:
                pass
            self._log("用户放弃恢复进度,已清空")
            return
        # 恢复: 保存目录,标记待扫描;扫描后把已识别结果套回去再继续分析
        self.scan_dir = prog.get("scan_dir") or self.scan_dir
        self.dir_var.set(self.scan_dir or "(未选择)")
        self._resume_results = {r["p"]: (r.get("c") or [], r.get("g") or "")
                                for r in prog["results"] if r.get("p")}
        # 加载已压缩备份记录: 重启后仍识别"已压缩"状态(防重复压缩/可恢复)
        self._backup_map = {os.path.normpath(p): v
                            for p, v in (prog.get("backups") or {}).items()}
        # 加载保护记录: 重启后保留"受保护"状态
        self._protected_paths = prog.get("protected") or []
        self._log("恢复进度: %d 张已识别, %d 条压缩备份, %d 张受保护"
                  % (len(self._resume_results), len(self._backup_map),
                     len(self._protected_paths)))
        self._set_status("正在恢复上次目录并继续分析...")
        self.pending_scan = True  # 扫描完自动开始识别
        self._start_scan(self.scan_dir)

    def _apply_resume(self):
        """扫描完成后把已识别结果套回同路径的图片,跳过重复识别。
        恢复模式按路径套用;增量模式要求 大小+修改时间 也一致(变化的重新分析)。"""
        applied = 0
        if self._resume_results:
            # 恢复表的 key 也规范化(兼容旧进度文件里的混合斜杠路径)
            norm_map = {os.path.normpath(p): v for p, v in self._resume_results.items()}
            for it in self.items:
                hit = norm_map.get(os.path.normpath(it.path))
                if hit:
                    cats, game = hit
                    if cats:
                        it.cats = list(cats)
                        it.game = game
                        applied += 1
            self._log("恢复结果套用 %d 张(免重复识别)" % applied)
            self._resume_results = None
        if self._incr_results:
            reused = 0
            changed = 0
            for it in self.items:
                hit = self._incr_results.get(os.path.normpath(it.path))
                if hit and hit[2]:  # 有已识别记录
                    if hit[0] == it.size and hit[1] == it.mtime:  # 未变化
                        it.cats = list(hit[2])
                        it.game = hit[3]
                        reused += 1
                    else:
                        changed += 1  # 变化了,重新分析
            new_total = len(self.items) - reused
            self._log("增量扫描: 复用 %d 张,重新分析 %d 张,新增/待分析共 %d 张"
                      % (reused, changed, new_total))
            self._set_status("增量扫描: 复用 %d 张已识别,待分析 %d 张"
                             % (reused, new_total))
            self._incr_results = None
            self._incr_files = None
        # 套用已压缩备份标记: 大小+修改时间一致且备份文件仍在,才算"已压缩"
        if self._backup_map:
            applied_b = 0
            for it in self.items:
                rec = self._backup_map.get(os.path.normpath(it.path))
                if (rec and rec.get("b") and os.path.exists(rec["b"])
                        and rec.get("s") == it.size and rec.get("m") == it.mtime):
                    it.backup = rec["b"]
                    applied_b += 1
            if applied_b:
                self._log("套用已压缩标记 %d 张(可恢复原图/防重复压缩)" % applied_b)
        # 套用保护标记: 路径一致即套用(保护针对文件本身,不要求未变化)
        if self._protected_paths:
            applied_p = 0
            prot_set = {os.path.normpath(p) for p in self._protected_paths}
            for it in self.items:
                if os.path.normpath(it.path) in prot_set:
                    it.protected = True
                    applied_p += 1
            if applied_p:
                self._log("套用保护标记 %d 张(禁止删除/压缩/剪切)" % applied_p)
            self._protected_paths = None

    # ---------- UI ----------

    def _build_ui(self):
        top = ttk.Frame(self, padding=(8, 6))
        top.pack(fill="x")
        ttk.Label(top, text="模型服务器:").pack(side="left")
        self.url_var = tk.StringVar(value=self.base_url)
        ttk.Entry(top, textvariable=self.url_var, width=34).pack(side="left", padx=4)
        ttk.Button(top, text="测试连接", command=self._test_conn).pack(side="left", padx=2)
        ttk.Button(top, text="选择文件夹", command=self._choose_dir).pack(side="left", padx=(16, 2))
        self.dir_var = tk.StringVar(value=self.scan_dir or "(未选择)")
        ttk.Label(top, textvariable=self.dir_var).pack(side="left", padx=4)
        # 右上角超链接(随窗口缩放固定在右侧空白处)
        link = tk.Label(top, text="源辰子的视频主页", fg="#0a73e8", cursor="hand2",
                        font=("Microsoft YaHei UI", 9, "underline"))
        link.pack(side="right", padx=10)
        link.bind("<Button-1>",
                  lambda e: webbrowser.open("https://space.bilibili.com/48614029"))
        link.bind("<Enter>", lambda e: link.configure(fg="#ff4d4f"))
        link.bind("<Leave>", lambda e: link.configure(fg="#0a73e8"))

        row2 = ttk.Frame(self, padding=(8, 2))
        row2.pack(fill="x")
        # ttk.Button 不支持直接设 font,需通过样式;开始分析按钮加粗突出
        ttk.Style(self).configure("Bold.TButton", font=("Microsoft YaHei UI", 9, "bold"))
        # 左侧操作按钮统一宽度: 容纳最长文字("移动到回收站"/"恢复原图(99)"=12单位),
        # 按钮文字切换(压缩↔恢复、保护↔解除)时布局不跳动
        BTN_W = 12
        self.analyze_btn = ttk.Button(row2, text="开始分析", width=BTN_W,
                                      command=self._toggle_analysis, style="Bold.TButton")
        self.analyze_btn.pack(side="left", padx=2)
        ttk.Separator(row2, orient="vertical").pack(side="left", fill="y", padx=10)
        ttk.Button(row2, text="移动到回收站", width=BTN_W,
                   command=self._delete_selected).pack(side="left", padx=2)
        self.compress_btn = ttk.Button(row2, text="压缩JPEG-%d%%" % SAVE_JPEG_QUALITY,
                                       width=BTN_W, command=self._on_compress_btn)
        self.compress_btn.pack(side="left", padx=2)
        # 保护按钮在剪切左边;右侧小三角下拉提供附加操作(压缩并保护),
        # 按钮本身默认功能始终是纯保护/解除保护
        self.protect_btn = ttk.Button(row2, text="保护图片", width=BTN_W,
                                      command=self._on_protect_btn)
        self.protect_btn.pack(side="left", padx=(2, 0))
        self.protect_menu_btn = ttk.Button(row2, text="▼", width=3,
                                           command=self._show_protect_menu)
        self.protect_menu_btn.pack(side="left", padx=(0, 2))
        ttk.Button(row2, text="剪切", width=6,
                   command=self._cut_selected).pack(side="left", padx=2)
        ttk.Separator(row2, orient="vertical").pack(side="left", fill="y", padx=10)
        ttk.Button(row2, text="全选", width=4, command=self._select_all).pack(side="left", padx=2)
        ttk.Button(row2, text="清空", width=4, command=self._clear_sel).pack(side="left", padx=2)
        ttk.Separator(row2, orient="vertical").pack(side="left", fill="y", padx=10)
        ttk.Label(row2, text="排序:").pack(side="left")
        self.sort_var = tk.StringVar(value="size")
        for _txt, _val in (("大小", "size"), ("修改时间", "mtime"),
                           ("宽度", "width"), ("高度", "height")):
            ttk.Radiobutton(row2, text=_txt, variable=self.sort_var,
                            value=_val, command=self._on_view_reset).pack(side="left", padx=2)
        self.sort_desc = tk.BooleanVar(value=True)
        ttk.Radiobutton(row2, text="降序", variable=self.sort_desc, value=True,
                        command=self._on_view_reset).pack(side="left", padx=2)
        ttk.Radiobutton(row2, text="升序", variable=self.sort_desc, value=False,
                        command=self._on_view_reset).pack(side="left", padx=2)
        ttk.Separator(row2, orient="vertical").pack(side="left", fill="y", padx=10)
        ttk.Label(row2, text="缩略图:").pack(side="left")
        self.thumb_var = tk.StringVar(value="128")
        for _sz in ("64", "128", "256"):
            ttk.Radiobutton(row2, text=_sz + "px", variable=self.thumb_var,
                            value=_sz, command=self._thumb_size_change).pack(side="left", padx=2)

        paned = ttk.PanedWindow(self, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=8, pady=4)
        left = ttk.Frame(paned, width=280)
        right = ttk.Frame(paned)
        paned.add(left, weight=0)
        paned.add(right, weight=1)
        self.tree = ttk.Treeview(left, show="tree")
        self.tree.pack(fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", lambda e: self._on_category_switch())
        self.view = ThumbView(right, on_check=lambda: self._update_status(force=True),
                              on_open=self._open_item,
                              on_thumb=self._request_thumb)
        self.view.pack(fill="both", expand=True)

        bottom = ttk.Frame(self, padding=(8, 4))
        bottom.pack(fill="x")
        self.progress = ttk.Progressbar(bottom, length=180, mode="determinate")
        self.progress.pack(side="left")
        ttk.Separator(bottom, orient="vertical").pack(side="left", fill="y", padx=6)
        ttk.Button(bottom, text="上页", width=4,
                   command=lambda: self._goto_page(-1)).pack(side="left", padx=2)
        ttk.Button(bottom, text="下页", width=4,
                   command=lambda: self._goto_page(1)).pack(side="left", padx=2)
        self.page_var = tk.StringVar(value="第 1/1 页")
        ttk.Label(bottom, textvariable=self.page_var).pack(side="left", padx=6)
        self.status_var = tk.StringVar(value="就绪")
        ttk.Label(bottom, textvariable=self.status_var).pack(side="left", padx=10)

    def _set_status(self, text):
        self.status_var.set(text)

    def _thumb_size_change(self):
        """切换缩略图显示大小(64/128/256),清空缓存重新生成。"""
        size = int(self.thumb_var.get())
        self.view.set_thumb_size(size)
        for it in self.items:
            it.photo = None  # 清空旧尺寸缓存
            it.checked = False  # 切换尺寸清空所有勾选
        self._on_view_reset()
        self._update_status(force=True)

    def _per_page(self):
        """每页实际容量: 按缩略图大小折算,保证页面总高度不超 Win32 子窗口
        坐标极限(~32000px,超出后深处渲染截断/留白)。默认112px不受影响仍为1000。
        行高估算加大余量(文字可换行到5行),最大窗口/高DPI下也不超限。"""
        row_h = self.view.thumb_box + 90          # 行高 ≈ 缩略图+勾选行+文字区(含换行余量)
        cols = max(1, self.view._cols)
        return max(100, min(PAGE_SIZE, (29000 // row_h) * cols))

    def _goto_page(self, delta):
        items = self._current_items()
        pp = self._per_page()
        total_pages = max(1, (len(items) + pp - 1) // pp)
        new_page = min(max(0, self.page + delta), total_pages - 1)
        if new_page != self.page:
            self.page = new_page
            # 翻页清除所有勾选(防止误操作上一页残留的选中)
            for it in self.items:
                it.checked = False
            self._refresh_view(keep_scroll=False)
            self.view.canvas.yview_moveto(0)  # 滚动条回顶部

    # ---------- 分类树 ----------

    def _build_tree(self):
        # 重建期间屏蔽 TreeviewSelect 事件(删除/插入节点会触发,导致重入崩溃)
        self._in_tree_rebuild = True
        try:
            sel = self._current_key()
            self.tree.delete(*self.tree.get_children())
            self.node_filter = {}
            # 单次全量遍历统计所有计数(十几万张时逐项多次遍历会卡死界面)
            counts = {}
            game_counts = {}
            sz = [0, 0, 0, 0]  # <10KB / 10K~100K / 100K~1M / 1M~5M
            big_n = big_gif_n = pend = 0
            for it in self.items:
                for c in it.cats:
                    counts[c] = counts.get(c, 0) + 1
                g = it.game
                if g:
                    if "game_scene" in it.cats:
                        k = ("game_scene", g)
                        game_counts[k] = game_counts.get(k, 0) + 1
                    if "game_character" in it.cats:
                        k = ("game_character", g)
                        game_counts[k] = game_counts.get(k, 0) + 1
                s = it.size
                if s < 10 * 1024:
                    sz[0] += 1
                elif s < 100 * 1024:
                    sz[1] += 1
                elif s < 1024 * 1024:
                    sz[2] += 1
                elif s <= BIG_BYTES:
                    sz[3] += 1
                if s > BIG_BYTES:
                    if it.fmt == "GIF":
                        big_gif_n += 1
                    else:
                        big_n += 1
                if not it.cats:
                    pend += 1
            for code in TOP_ORDER:
                key = "code:" + code
                self.tree.insert("", "end", iid=key, text="%s (%d)" % (CAT_LABEL[code], counts.get(code, 0)), open=True)
                self.node_filter[key] = self._filter_cat(code)
            for gname in GROUP_ORDER:
                gkey = "group:" + gname
                gcount = sum(counts.get(c, 0) for c in GROUP_CODES[gname])
                self.tree.insert("", "end", iid=gkey, text="%s (%d)" % (gname, gcount), open=True)
                self.node_filter[gkey] = self._filter_group(gname)
                for code in GROUP_CODES[gname]:
                    key = "code:" + code
                    self.tree.insert(gkey, "end", iid=key,
                                     text="%s (%d)" % (CAT_LABEL[code], counts.get(code, 0)))
                    self.node_filter[key] = self._filter_cat(code)
                    # 游戏名子节点
                    if code in ("game_scene", "game_character"):
                        for gm in sorted(gm2 for (c, gm2) in game_counts if c == code):
                            gk = "game:%s:%s" % (code, gm)
                            self.tree.insert(key, "end", iid=gk,
                                             text="%s (%d)" % (gm, game_counts[(code, gm)]))
                            self.node_filter[gk] = self._filter_game(code, gm)
            # 大小范围分类(全部图片,可与内容分类重复;从小到大排列)
            for iid, label, pred, n in (
                ("sz_tiny",  "<10KB",      lambda it: it.size < 10 * 1024, sz[0]),
                ("sz_small", "10KB~100KB", lambda it: 10 * 1024 <= it.size < 100 * 1024, sz[1]),
                ("sz_mid",   "100KB~1MB",  lambda it: 100 * 1024 <= it.size < 1024 * 1024, sz[2]),
                ("sz_large", "1MB~5MB",    lambda it: 1024 * 1024 <= it.size <= BIG_BYTES, sz[3]),
            ):
                self.tree.insert("", "end", iid=iid, text="%s (%d)" % (label, n))
                self.node_filter[iid] = pred
            self.tree.insert("", "end", iid="big", text=">5MB(非GIF) (%d)" % big_n)
            self.node_filter["big"] = self._filter_big()
            self.tree.insert("", "end", iid="big_gif", text=">5MB(GIF) (%d)" % big_gif_n)
            self.node_filter["big_gif"] = self._filter_big_gif()
            self.tree.insert("", "end", iid="pending", text="待识别 (%d)" % pend)
            self.node_filter["pending"] = self._filter_pending()
            if sel and self.tree.exists(sel):
                self.tree.selection_set(sel)
        finally:
            self._in_tree_rebuild = False

    @staticmethod
    def _filter_cat(code):
        return lambda it: code in it.cats

    @staticmethod
    def _filter_group(gname):
        codes = set(GROUP_CODES[gname])
        return lambda it: any(c in codes for c in it.cats)

    @staticmethod
    def _filter_game(code, game):
        return lambda it: code in it.cats and it.game == game

    @staticmethod
    def _filter_big():
        return lambda it: it.is_big

    @staticmethod
    def _filter_big_gif():
        return lambda it: it.is_big_gif

    @staticmethod
    def _filter_pending():
        return lambda it: not it.cats

    def _current_key(self):
        sel = self.tree.selection()
        return sel[0] if sel else None

    def _invalidate_sort(self):
        """条目增删/大小变化时调用,让排序缓存失效。"""
        self._sort_dirty = True

    def _current_items(self):
        key = self._current_key()
        mode = self.sort_var.get()
        rev = self.sort_desc.get()
        # 排序结果缓存: 条目未变时直接复用(识别中每2秒刷新不再重排14万条)
        if (not self._sort_dirty and self._sorted_cache is not None
                and self._sorted_cache[0] == mode and self._sorted_cache[1] == rev
                and len(self._sorted_cache[2]) == len(self.items)):
            base = self._sorted_cache[2]
        else:
            base = list(self.items)
            if mode == "mtime":
                base.sort(key=lambda it: it.mtime, reverse=rev)
            elif mode == "width":
                base.sort(key=lambda it: it.w, reverse=rev)
            elif mode == "height":
                base.sort(key=lambda it: it.h, reverse=rev)
            else:
                base.sort(key=lambda it: it.size, reverse=rev)
            self._sorted_cache = (mode, rev, base)
            self._sort_dirty = False
        if key is None or key not in getattr(self, "node_filter", {}):
            return base
        pred = self.node_filter[key]
        return [it for it in base if pred(it)]

    def _refresh_view(self, on_done=None, keep_scroll=True):
        items = self._current_items()
        pp = self._per_page()
        total_pages = max(1, (len(items) + pp - 1) // pp)
        self.page = min(max(0, self.page), total_pages - 1)
        start = self.page * pp
        self.view.set_items(items[start:start + pp], on_done=on_done,
                            keep_scroll=keep_scroll)
        self.page_var.set("第 %d/%d 页" % (self.page + 1, total_pages))
        self._update_status()

    def _on_view_reset(self):
        """视图内容变化(排序切换等): 回到顶部重建,防止停在空白区。"""
        self._refresh_view(keep_scroll=False)
        self.view.canvas.yview_moveto(0)

    def _on_category_switch(self):
        """切换分类: 大分类时弹加载小窗,格子分片异步构建(界面持续响应),
        构建完成后自动关窗并把滚动条拉回顶部。"""
        if self._in_tree_rebuild or self._switching:
            return  # 树重建/切换处理中触发的选择事件一律忽略(防重入崩溃)
        # 树重建回设选择会异步触发<<TreeviewSelect>>(守卫已复位): 选择未变化则忽略,
        # 否则识别中每2秒误触发一次——清勾选/回页0/整页重建/滚动跳顶
        _sel_key = self._current_key()
        if _sel_key == self._last_sel_key:
            return
        self._last_sel_key = _sel_key
        self._switching = True
        try:
            self.page = 0
            # 切换分类清除所有勾选(防止误操作上个分类残留的选中)
            for it in self.items:
                it.checked = False
            items = self._current_items()
            total = len(items)
            if total > self._per_page():  # 大分类: 弹加载提示窗(非阻塞)
                win = tk.Toplevel(self)
                win.withdraw()  # 先隐藏,定位好再显示(避免左上角闪现)
                win.title("加载中")
                win.resizable(False, False)
                win.transient(self)
                ttk.Label(win, text="正在加载 %d 张缩略图..." % total,
                          padding=(12, 10)).pack(anchor="w")
                pb = ttk.Progressbar(win, mode="indeterminate", length=280)
                pb.pack(padx=12, pady=(0, 10))
                pb.start(12)
                win.update_idletasks()
                # 直接定位到主窗口中央后再显示
                w = win.winfo_width() or 320
                h = win.winfo_height() or 110
                x = self.winfo_rootx() + (self.winfo_width() - w) // 2
                y = self.winfo_rooty() + (self.winfo_height() - h) // 2
                win.geometry("+%d+%d" % (max(0, x), max(0, y)))
                win.deiconify()

                def _finish():
                    try:
                        pb.stop()
                        win.destroy()
                    except Exception:
                        pass
                    self.view.canvas.yview_moveto(0)  # 滚动条拉到最顶
                    self._switching = False

                self._refresh_view(on_done=_finish)  # 分片构建,完成时关窗
                return  # _finish 里复位 _switching
            self._refresh_view(keep_scroll=False)
            self.view.canvas.yview_moveto(0)
            self._switching = False
        except Exception as e:
            self._log("分类切换异常: %s" % e)
            self._switching = False

    def _update_status(self, force=False):
        # 识别中高频调用节流(十几万张时每次全量统计会拖垮UI);勾选变化等交互事件走 force
        now = time.time()
        if (not force and self.busy
                and now - self._last_status_t < STATUS_REFRESH_SEC):
            return
        self._last_status_t = now
        checked = sum(1 for it in self.items if it.checked)
        checked_bytes = sum(it.size for it in self.items if it.checked)
        checked_gb = checked_bytes / (1024.0 ** 3)
        total_bytes = sum(it.size for it in self.items)
        total_gb = total_bytes / (1024.0 ** 3)
        # 只计数不排序(大目录下排序会卡界面)
        key = self._current_key()
        if key is None or key not in getattr(self, "node_filter", {}):
            n_view = len(self.items)
            view_bytes = total_bytes
        else:
            pred = self.node_filter[key]
            n_view = 0
            view_bytes = 0
            for it in self.items:
                if pred(it):
                    n_view += 1
                    view_bytes += it.size
        view_gb = view_bytes / (1024.0 ** 3)
        text = "共 %d 张 (%.2f GB) | 当前视图 %d 张 (%.2f GB) | 已勾选 %d 张 (%.2f GB)" \
               % (len(self.items), total_gb, n_view, view_gb, checked, checked_gb)
        if self.busy:  # 识别中: 追加已分析进度和 ETA
            analyzed_gb = self._analyzed_bytes / (1024.0 ** 3)
            total_a_gb = self._analyze_total_bytes / (1024.0 ** 3)
            text += " | 已分析 %d/%d (%.2f/%.2f GB)" \
                    % (self._analyzed, self._analyze_total, analyzed_gb, total_a_gb)
            text += self._eta_str
        self._set_status(text)
        # 勾选的都是本程序压缩过的图片时,按钮切换为"恢复原图"
        sel = [it for it in self.items if it.checked]
        if sel and all(it.backup for it in sel):
            self.compress_btn.configure(text="恢复原图(%d)" % len(sel))
        else:
            self.compress_btn.configure(text="压缩JPEG-%d%%" % SAVE_JPEG_QUALITY)
        # 勾选的都是受保护图片时,按钮切换为"解除保护";有勾选时显示数量
        if sel and all(it.protected for it in sel):
            self.protect_btn.configure(text="解除保护(%d)" % len(sel))
        elif sel:
            self.protect_btn.configure(text="保护图片(%d)" % len(sel))
        else:
            self.protect_btn.configure(text="保护图片")

    # ---------- 双击打开 / 外部修改监控 ----------

    def _open_item(self, item):
        """双击缩略图: 用系统关联程序打开图片,并开始监控其外部修改/删除。"""
        if item.gone:
            messagebox.showinfo("提示", "该文件已被删除: %s" % item.path)
            return
        try:
            os.startfile(item.path)  # Windows: 用系统关联程序打开
            st = os.stat(item.path)
            self.opened[item.path] = (st.st_mtime, st.st_size)
        except OSError as e:
            messagebox.showerror("打开失败", "%s\n%s" % (item.path, e))

    def _watch_opened(self):
        """定期检查双击打开/剪切过的文件是否被外部修改/删除,同步窗口状态。"""
        watch = dict(self.opened)
        for p in self.cut_paths:  # 剪切的文件也监控(粘贴后原文件消失)
            watch.setdefault(p, None)
        if watch:
            changed_paths = []
            for path, stamp in list(watch.items()):
                try:
                    st = os.stat(path)
                except OSError:
                    # 文件被外部删除/剪切粘贴走: 从列表移除
                    for it in list(self.items):
                        if it.path == path:
                            self.items.remove(it)
                            changed_paths.append(path)
                            break
                    self.opened.pop(path, None)
                    self.cut_paths.discard(path)
                    continue
                if stamp is not None and (st.st_mtime != stamp[0] or st.st_size != stamp[1]):
                    # 文件被外部修改: 重新读取属性
                    self.opened[path] = (st.st_mtime, st.st_size)
                    for it in self.items:
                        if it.path == path:
                            try:
                                with Image.open(path) as im:
                                    it.w, it.h = im.size
                                    it.fmt = im.format or "?"
                                    it.animated = bool(getattr(im, "is_animated", False))
                                    it.exif = exif_summary(im)
                            except Exception:
                                pass
                            it.size = st.st_size
                            it.mtime = st.st_mtime
                            it.changed = True
                            it.photo = None  # 缩略图重新生成
                            self.thumb_pool.submit(self._thumb_job, path)
                            self.view.refresh_item(it)
                            changed_paths.append(path)
                            break
            if changed_paths:
                self._invalidate_sort()  # 外部增删/修改影响排序
                self._build_tree()
                self._refresh_view()
                self._set_status("检测到 %d 个文件被外部移动/修改/删除,已同步" % len(changed_paths))
        self.after(WATCH_INTERVAL, self._watch_opened)

    # ---------- 扫描 ----------

    def _choose_dir(self):
        d = filedialog.askdirectory(initialdir=self.scan_dir or None)
        if not d:
            return
        self.scan_dir = d
        self.dir_var.set(d)
        self._save_config()
        # 同一目录已有扫描记录: 提示增量扫描(只分析新增/变化)或删除记录全部重扫
        prog = self._load_progress()
        if (prog and prog.get("files")
                and os.path.normpath(prog.get("scan_dir") or "") == os.path.normpath(d)):
            n_prev = len(prog["files"])
            n_done = prog.get("analyzed", 0)
            # 已压缩备份记录始终加载(与分析记录无关,防重复压缩/可恢复)
            self._backup_map = {os.path.normpath(p): v
                                for p, v in (prog.get("backups") or {}).items()}
            # 保护记录同样加载(保护针对文件本身,始终有效)
            self._protected_paths = prog.get("protected") or []
            choice = messagebox.askyesnocancel(
                "发现扫描记录",
                "该目录上次已扫描(保存于 %s):\n\n"
                "共 %d 张,已识别 %d 张\n\n"
                "是 = 增量扫描(跳过未变化的已识别图片,只分析新增/变化的)\n"
                "否 = 删除记录,全部重新扫描\n"
                "取消 = 中止" % (prog.get("saved_at", "?"), n_prev, n_done))
            if choice is None:  # 取消
                return
            if choice:  # 增量: 复用记录(路径+大小+修改时间 一致才套用结果)
                # 大小/修改时间取自 files 记录(results 里没有这两个字段)
                sm = {os.path.normpath(f["p"]): (f.get("s"), f.get("m"))
                      for f in prog["files"] if f.get("p")}
                self._incr_results = {}
                for r in prog.get("results", []):
                    if not r.get("p"):
                        continue
                    np_ = os.path.normpath(r["p"])
                    s, m = sm.get(np_, (None, None))
                    self._incr_results[np_] = (s, m, r.get("c") or [], r.get("g") or "")
                self._incr_files = sm
                self._log("增量扫描: 已识别记录 %d 条,压缩备份记录 %d 条"
                          % (len(self._incr_results), len(self._backup_map)))
            else:  # 删除记录(压缩备份标记保留,防重复压缩)
                try:
                    os.remove(PROGRESS_PATH)
                except OSError:
                    pass
                self._incr_results = None
                self._incr_files = None
                self._log("用户删除记录,全部重新扫描(保留 %d 条压缩备份标记)"
                          % len(self._backup_map))
        self._start_scan(d)

    def _start_scan(self, root):
        """后台线程扫描,避免大量图片时界面卡死。"""
        if self.scanning:
            return
        self.scanning = True
        self.items = []
        self.view.set_items([])
        self.page = 0
        self.progress["value"] = 0          # 重置进度条
        self.view.canvas.yview_moveto(0)    # 滚动条拉到最上面
        self.opened.clear()
        threading.Thread(target=self._scan_worker, args=(root,), daemon=True).start()

    def _scan_worker(self, root):
        """扫描线程: 遍历目录读取信息,进度经队列回传 UI。顶层异常保护: 任何未捕获
        异常都会记日志并通知UI,不再静默死线程(曾导致界面永远停在"读取信息")。"""
        try:
            self._scan_worker_impl(root)
        except Exception as e:
            self._log("!!! 扫描线程异常(终止): %s" % e)
            self.q.put(("scan_failed", str(e)))

    def _scan_worker_impl(self, root):
        root = os.path.normpath(root)  # 统一路径分隔符(混合斜杠会让回收站/IO操作失败)
        t_walk = time.time()
        self._log("=== 开始扫描目录: %s ===" % root)
        self.q.put(("status", "正在遍历目录(列出全部图片文件)..."))
        files = []
        ndir = 0
        for dirpath, _dirs, names in os.walk(root):
            ndir += 1
            for name in names:
                if os.path.splitext(name)[1].lower() in IMAGE_EXTS:
                    files.append(os.path.normpath(os.path.join(dirpath, name)))
            if ndir % 500 == 0:  # 遍历阶段也回传进度,不再长时间无反馈
                self.q.put(("status", "正在遍历目录... 已扫 %d 个目录, 发现 %d 张图片"
                            % (ndir, len(files))))
        # 遍历日志只记汇总(几万子目录逐条写会撑爆日志文件)
        self._log("遍历完成: %d 个目录, %d 个图片文件 (耗时 %.1f 秒)"
                  % (ndir, len(files), time.time() - t_walk))
        # 加载上次记录: 路径+大小+修改时间一致的文件跳过PIL打开,直接复用宽高/格式
        reuse = {}
        try:
            with open(PROGRESS_PATH, "r", encoding="utf-8") as f:
                prog = json.load(f)
            if os.path.normpath(prog.get("scan_dir") or "") == root:
                for fr in prog.get("files", []):
                    # 只认新版记录(含 w/h/f/a 四字段)
                    if fr.get("w") is not None:
                        reuse[os.path.normpath(fr["p"])] = (
                            fr["s"], fr["m"], fr["w"], fr["h"], fr.get("f") or "?",
                            bool(fr.get("a")))
        except Exception:
            reuse = {}
        self._log("扫描完成: 开始并行读取信息(%d 线程),复用上次记录 %d 条..."
                  % (SCAN_THREADS, len(reuse)))
        self.q.put(("status", "扫描到 %d 个图片文件,读取信息..." % len(files)))

        def _read_one(arg):
            """并行读取单个文件信息;先 stat,与上次记录一致则免打开直接复用。
            失败返回 None。"""
            path, rec = arg
            try:
                st = os.stat(path)
            except OSError:
                return None
            if rec is not None and rec[0] == st.st_size and rec[1] == st.st_mtime:
                # 文件未变化: 直接用上次的宽高/格式,不打开文件(快几十倍,躲开杀软扫描)
                return ImageItem(path, st.st_size, st.st_mtime,
                                 rec[2], rec[3], rec[4], rec[5])
            try:
                with open_best_image(path) as im:
                    w, h = im.size
                    fmt = im.format or "?"
                    # MPO(相机 JPEG 主图+缩略图/景深帧)不是真动图,第一帧即主图,不按动图处理
                    animated = bool(getattr(im, "is_animated", False)) and fmt != "MPO"
                    exif = exif_summary(im)
            except Exception:
                return None
            item = ImageItem(path, st.st_size, st.st_mtime, w, h, fmt, animated)
            item.exif = exif
            return item

        bad = 0
        bad_paths = []
        batch = []
        done_n = 0
        # 分块提交: 每块只在途几个批次,避免一次性提交14万个Future;
        # 块内并行、块间顺序,进度持续回传不会被单个慢文件卡死整条链
        CHUNK = max(SCAN_THREADS * 16, 512)
        with ThreadPoolExecutor(max_workers=SCAN_THREADS) as pool:
            idx = 0
            while idx < len(files):
                chunk = files[idx:idx + CHUNK]
                args = [(p, reuse.get(p)) for p in chunk]
                for item in pool.map(_read_one, args):
                    done_n += 1
                    if item is None:
                        bad += 1
                        if len(bad_paths) < 200:  # 只记前200条坏文件日志,防止日志爆炸
                            bad_paths.append(files[done_n - 1])
                        continue
                    batch.append(item)
                    if len(batch) >= 200:  # 分批回传,UI 逐批追加
                        self.q.put(("scan_items", batch))
                        batch = []
                    if done_n % 200 == 0 or done_n == len(files):
                        # 进度条+计数回传(每200张一报,主线程再节流绘制)
                        self.q.put(("scan_progress", (done_n, len(files))))
                idx += CHUNK
        for p in bad_paths:
            self._log("无法读取(跳过): %s" % p)
        if bad > len(bad_paths):
            self._log("无法读取(跳过): 其余 %d 个坏文件未逐条记录" % (bad - len(bad_paths)))
        if batch:
            self.q.put(("scan_items", batch))
        self.q.put(("scan_done", (len(files), bad)))

    # ---------- 连接测试 ----------

    def _test_conn(self):
        url = self.url_var.get().strip()
        try:
            req = urllib.request.Request(url.rstrip("/") + "/models")
            with urllib.request.urlopen(req, timeout=10) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            names = ", ".join(m.get("id", "?") for m in data.get("data", []))
            messagebox.showinfo("连接成功", "服务可用。\n模型: %s" % (names or "(无)"))
        except Exception as e:
            messagebox.showerror("连接失败", str(e))

    # ---------- 分析 ----------

    def _toggle_analysis(self):
        """识别/停止切换: 空闲时开始识别,识别中则停止。"""
        if self.busy:
            self._stop_analysis()
        else:
            self._start_analysis()

    def _set_busy(self, busy):
        self.busy = busy
        self.analyze_btn.configure(text="停止分析" if busy else "开始分析")

    def _start_analysis(self):
        if self.scanning:
            messagebox.showinfo("提示", "正在扫描/读取图片信息中,请稍候(读取完成后会自动开始识别或可再点开始分析)。")
            return
        if self.busy:
            return
        self.base_url = self.url_var.get().strip() or DEFAULT_BASE_URL
        self._save_config()
        if not self.items:
            # 启动后直接分析: 目录已在界面显示但列表为空时,先自动扫描再识别
            if self.scan_dir and os.path.isdir(self.scan_dir):
                self.pending_scan = True
                self._set_status("正在扫描上次文件夹,完成后自动开始识别...")
                self._start_scan(self.scan_dir)
                return
            messagebox.showinfo("提示", "请先选择文件夹。")
            return
        todo = [it for it in self.items if not it.cats]
        if not todo:
            messagebox.showinfo("提示", "没有待识别的图片(可先选择文件夹)。")
            return
        self.stop_flag = False
        self._set_busy(True)
        self._analyzed_bytes = 0
        self._analyze_total_bytes = sum(it.size for it in todo)
        self._analyze_start = time.time()
        # 进度条基线: 本次分析前已识别的数量(含恢复/增量复用的),按全部图片比例显示
        self._analyzed_base = sum(1 for it in self.items if it.cats)
        self._set_status("开始识别 %d 张..." % len(todo))
        self._analysis_thread = threading.Thread(target=self._analyze_worker, args=(todo,), daemon=True)
        self._analysis_thread.start()

    def _stop_analysis(self):
        self.stop_flag = True
        self._set_status("正在停止,等待当前批次完成...")

    def _analyze_worker(self, todo):
        start_time = time.time()
        # 流水线: 多个预读线程提前解码/缩图,识别线程只管发请求(两阶段并行)
        from concurrent.futures import ThreadPoolExecutor
        batches = []
        i = 0
        while i < len(todo):
            batch = []
            imgs = 0
            while i < len(todo) and len(batch) < MAX_ITEMS_PER_REQ:
                est = 3 if max(todo[i].w, todo[i].h) / float(max(1, min(todo[i].w, todo[i].h))) >= 3 else 1
                if imgs + est > MAX_IMAGES_PER_REQ and batch:
                    break
                imgs += est
                batch.append(todo[i])
                i += 1
            batches.append(batch)
        total = len(todo)
        done = 0
        done_lock = threading.Lock()  # 多识别线程并发累加计数

        # 预读队列: (batch, preps),容量 PREP_LOOKAHEAD(内存大,多缓冲)
        prep_q = queue.Queue(maxsize=PREP_LOOKAHEAD)
        prep_lock = threading.Lock()
        prep_idx = [0]  # 多个预读线程分摊批号

        def prep_worker():
            while True:
                with prep_lock:
                    if prep_idx[0] >= len(batches) or self.stop_flag:
                        break
                    k = prep_idx[0]
                    prep_idx[0] += 1
                preps = [prepare_item(it) for it in batches[k]]
                prep_q.put((batches[k], preps))
            # 最后一个退出的预读线程放哨兵由外层统一处理

        prep_threads = [threading.Thread(target=prep_worker, daemon=True)
                        for _ in range(PREP_THREADS)]
        for t in prep_threads:
            t.start()

        def req_worker():
            nonlocal done
            last_save = time.time()  # 识别线程自主保存: 每60秒落盘,不依赖UI线程
            while True:
                item = prep_q.get()
                if item is None:
                    break
                batch, preps = item
                if self.stop_flag:
                    continue
                try:
                    results = classify_batch(self.base_url, batch, preps)
                    for idx, it in enumerate(batch):
                        cats, game = results.get(idx, (["other"], ""))
                        it.cats = cats
                        it.game = game
                        self._log("识别: %s -> [%s]%s"
                                  % (it.path, ",".join(cats),
                                     (" game=" + game) if game else ""))
                except Exception as e:
                    for it in batch:
                        it.status = "识别失败"
                    self._log("批次失败(%d 张跳过): %s" % (len(batch), e))
                    self.q.put(("status", "批次失败: %s" % e))
                with done_lock:
                    done += len(batch)
                    cur = done
                    self._analyzed_bytes += sum(it.size for it in batch)
                    cur_bytes = self._analyzed_bytes
                    elapsed = time.time() - start_time
                    session_secs = self._cumulative_secs + elapsed
                    used_str = "已用 %s (累计 %s)" % (
                        fmt_secs(elapsed), fmt_secs(session_secs))
                    if cur > 0 and cur < total:
                        avg_per_item = elapsed / cur
                        remaining = avg_per_item * (total - cur)
                        self._eta_str = " | %s | 剩余约 %s" % (
                            used_str, fmt_secs(remaining))
                    else:
                        self._eta_str = " | %s" % used_str
                    # 每60秒由识别线程直接落盘(UI线程冻结时也能保存,防强制退出丢结果)
                    if time.time() - last_save >= 60:
                        last_save = time.time()
                        need_save = True
                    else:
                        need_save = False
                self.q.put(("progress", (cur, total, cur_bytes)))
                if need_save:
                    self._save_progress_async()

        with ThreadPoolExecutor(max_workers=PARALLEL_REQS) as pool:
            futs = [pool.submit(req_worker) for _ in range(PARALLEL_REQS)]
            for t in prep_threads:
                t.join()  # 全部预读完成后放哨兵
            for _ in range(PARALLEL_REQS):
                prep_q.put(None)  # 每个识别线程一个结束哨兵
            for f in futs:
                f.result()
        self.q.put(("done", (done, total)))

    # ---------- 队列轮询 ----------

    def _poll(self):
        try:
            self._poll_once()
        except Exception as e:
            # 全局保护: 任何单条消息处理出错都不能击穿主循环导致退出
            self._log("消息处理异常(已忽略): %s" % e)
        self.after(100, self._poll)

    def _poll_once(self):
        try:
            while True:
                kind, payload = self.q.get_nowait()
                self._handle_msg(kind, payload)
        except queue.Empty:
            pass

    def _handle_msg(self, kind, payload):
        if kind == "status":
            self._set_status(payload)
        elif kind == "scan_progress":
            # 读取信息进度: 进度条+计数(每200张一报,这里按0.2秒节流绘制防UI压力)
            done, total = payload
            self.progress["maximum"] = max(1, total)
            self.progress["value"] = done
            now = time.time()
            if now - self._last_status_t >= 0.2 or done >= total:
                self._last_status_t = now
                pct = done * 100.0 / max(1, total)
                self._set_status("读取图片信息 %d/%d (%.0f%%) ..." % (done, total, pct))
        elif kind == "scan_items":
            self.items.extend(payload)
            for it in payload:
                self._item_by_path[it.path] = it
            self._invalidate_sort()
        elif kind == "scan_done":
            total, bad = payload
            self.scanning = False
            self._item_by_path = {it.path: it for it in self.items}  # 全量重建索引
            self._invalidate_sort()
            self._apply_resume()  # 恢复上次已识别结果(跳过重复识别)
            self._build_tree()
            self._refresh_view(keep_scroll=False)
            self.view.canvas.yview_moveto(0)
            self._set_status("扫描完成: %d 张(跳过损坏 %d 张)" % (len(self.items), bad))
            if self.pending_scan:  # 启动后直接分析入口
                self.pending_scan = False
                self.after(100, self._start_analysis)
        elif kind == "scan_failed":
            # 扫描线程异常: 复位状态并提示(不再静默卡死)
            self.scanning = False
            self._set_status("扫描失败: %s" % payload)
            messagebox.showerror("扫描失败", "扫描过程中出错:\n%s" % payload)
        elif kind == "progress":
            done, total, abytes = payload
            # 进度条按全部图片比例: (分析前已识别 + 本次已完成) / 全部
            all_total = max(1, len(self.items))
            self.progress["maximum"] = all_total
            self.progress["value"] = min(all_total, self._analyzed_base + done)
            self._analyzed = done        # 状态栏追加显示(本次会话)
            self._analyze_total = total
            self._analyzed_bytes = abytes
            self._update_status()
            # 识别中节流刷新分类树/视图(每 TREE_REFRESH_SEC 秒最多一次);
            # 只更新文字不重建格子(重建300格≈1200控件,是卡顿主因)
            now = time.time()
            if now - self._tree_refresh_t >= TREE_REFRESH_SEC:
                self._tree_refresh_t = now
                self._build_tree()
                self.view.update_texts()
        elif kind == "tree":
            self._build_tree()
            self._refresh_view()
        elif kind == "done":
            done, total = payload
            self._set_busy(False)
            if self._analyze_start is not None:
                # 本次会话分析用时计入累计(跨会话保存在配置文件)
                session = time.time() - self._analyze_start
                self._cumulative_secs += session
                self._analyze_start = None
                self._save_config()
                self._log("本次分析用时 %s,累计 %s"
                          % (fmt_secs(session), fmt_secs(self._cumulative_secs)))
            self._eta_str = ""
            self._invalidate_sort()  # 识别结果变化影响分类树/排序
            self._build_tree()
            self._refresh_view()
            self._set_status("识别完成 %d/%d 张" % (done, total))
            # 识别完成: 保存完成日志(保留全部结果,下次打开可恢复继续整理)
            self._save_progress_async()
            self._log("识别完成: %d/%d 张,结果已保存(下次打开可恢复继续整理)" % (done, total))
        elif kind == "compress_done":
            # 压缩/恢复完成: 主线程刷新界面、弹结果窗(变大的先询问复原)
            payload = payload  # (lines, ok, skip, fail, bigger, title, [total_orig, total_new, sel, backup_dir])
            lines, ok, skip, fail, bigger, title = payload[:6]
            extra = payload[6:]
            sel = extra[2] if len(extra) > 2 else []
            backup_dir = extra[3] if len(extra) > 3 else ""
            if sel:
                self._load_thumbs([it for it in sel if it.photo is None])
            # 压缩并保护: 压缩完成后给这批图片自动打保护标记
            if self._pending_protect is not None:
                n_prot = 0
                for it in self.items:
                    if os.path.normpath(it.path) in self._pending_protect:
                        if not it.protected:
                            it.protected = True
                            n_prot += 1
                        self._log("保护(压缩并保护): %s" % it.path)
                if n_prot:
                    self._log("=== 压缩并保护: %d 张已压缩并保护 ===" % n_prot)
                    self._set_status("已压缩并保护 %d 张" % n_prot)
                self._pending_protect = None
            # 操作完成自动清空勾选(压缩/恢复的图片不再保留在选中状态)
            for it in self.items:
                it.checked = False
            self._invalidate_sort()  # 压缩/恢复改变了大小,排序缓存失效
            self._build_tree()
            self._refresh_view()
            self._update_status(force=True)
            # 压缩后变大的文件: 弹窗询问是否从备份复原(只列变大的那几个)
            if bigger:
                msg_lines = ["以下 %d 个文件压缩后反而变大:" % len(bigger), ""]
                for _it, _p, _b, osz, nsz in bigger:
                    msg_lines.append("%s: %s -> %s" % (_it.name, fmt_size(osz), fmt_size(nsz)))
                msg_lines.append("")
                msg_lines.append("是否复原这些文件?(是=从备份复原,否=保留压缩后文件)")
                if messagebox.askyesno("压缩后变大", "\n".join(msg_lines)):
                    restored = 0
                    for it, path, backup, orig_size, _new in bigger:
                        try:
                            shutil.copy2(backup, path)
                            it.size = orig_size
                            st = os.stat(path)
                            it.mtime = st.st_mtime
                            with Image.open(path) as _im:
                                it.fmt = _im.format or it.fmt
                            it.photo = None
                            it.backup = None  # 已复原,不再是"已压缩"状态
                            self._log("压缩复原: %s (备份: %s)"
                                      % (it.path, os.path.basename(backup)))
                            restored += 1
                        except Exception as e:
                            self._log("压缩复原失败: %s (%s)" % (it.path, e))
                    self._load_thumbs([it for it, _p, _b, _o, _n in bigger if it.photo is None])
                    self._invalidate_sort()  # 复原改变了大小
                    self._build_tree()
                    self._refresh_view()
                    self._update_status(force=True)
                    lines.append("")
                    lines.append("已复原 %d/%d 个变大的文件" % (restored, len(bigger)))
                else:
                    lines.append("")
                    lines.append("保留 %d 个变大的压缩结果" % len(bigger))
            footer = ""
            if title == "压缩结果" and len(extra) >= 2:
                total_orig, total_new = extra[0], extra[1]
                lines.append("")
                if total_orig > 0:
                    pct = (1.0 - total_new / float(total_orig)) * 100
                    lines.append("%-40s %12s %12s" % ("总计", fmt_size(total_orig),
                                                      fmt_size(total_new)))
                    lines.append("总节省: %.1f%%" % pct)
                footer = "成功 %d,跳过 %d,失败 %d%s\n备份目录: %s" % (
                    ok, skip, fail, (", 变大 %d" % len(bigger)) if bigger else "",
                    backup_dir)
            elif title == "恢复原图结果":
                footer = "成功 %d,失败 %d" % (ok, fail)
            # 后台线程落盘(14万条JSON序列化在UI线程会卡界面)
            self._save_progress_async()
            self._show_result(title, "\n".join(lines), footer)
        elif kind == "thumb":
            path, pil = payload
            it = self._item_by_path.get(path)  # 索引 O(1) 查找(全表扫描在14万张时每条卡UI)
            if it is not None:
                it.photo = ImageTk.PhotoImage(pil)
                self.view.refresh_item(it)
                # LRU 记录,超出上限淘汰最久未用的缩略图(释放内存)
                if path in self._photo_lru:
                    self._photo_lru.remove(path)
                self._photo_lru.append(path)
                while len(self._photo_lru) > THUMB_CACHE_MAX:
                    old = self._photo_lru.pop(0)
                    oit = self._item_by_path.get(old)
                    if oit is not None:
                        oit.photo = None  # 释放 PhotoImage

    # ---------- 选择操作 ----------

    def _selected_items(self):
        # 所有分类共用同一份 ImageItem 对象,勾选/删除/压缩状态天然跨分类同步
        return [it for it in self.items if it.checked]

    def _select_all(self):
        for it in self.view.items:
            it.checked = True
        self._refresh_view()

    def _clear_sel(self):
        for it in self.items:
            it.checked = False
        self._refresh_view()

    # ---------- 剪切(放入系统剪贴板,粘贴即移动) ----------

    def _cut_selected(self):
        """把选中文件放入系统剪贴板(剪切语义),在资源管理器任意文件夹粘贴即移动过去。"""
        sel = [it for it in self._selected_items() if not it.gone and not it.protected]
        prot_n = sum(1 for it in self._selected_items() if it.protected)
        if not sel:
            if prot_n:
                messagebox.showinfo("提示", "勾选的 %d 张图片均为受保护状态,请先解除保护。" % prot_n)
            else:
                messagebox.showinfo("提示", "请先勾选要剪切的图片。")
            return
        paths = [os.path.normpath(it.path) for it in sel]  # 统一分隔符
        try:
            _clipboard_set_files(paths, cut=True)
        except Exception as e:
            self._log("剪切失败: %s" % e)
            messagebox.showerror("剪切失败", str(e))
            return
        self._set_status("已剪切 %d 个文件,到目标文件夹按 Ctrl+V 粘贴即移动" % len(paths))
        self._log("=== 剪切 %d 个文件到剪贴板 ===" % len(paths))
        for p in paths:
            self._log("剪切: %s (待粘贴移动)" % p)
        # 粘贴后原文件消失会被监控标记;这里先记录待清理路径
        self.cut_paths.update(paths)
        # 剪切完成自动清空勾选
        for it in self.items:
            it.checked = False
        self._refresh_view()
        self._update_status(force=True)

    # ---------- 删除(回收站) ----------

    def _delete_selected(self):
        all_sel = self._selected_items()
        sel = [it for it in all_sel if not it.protected]
        prot_n = len(all_sel) - len(sel)
        if not sel:
            if prot_n:
                messagebox.showinfo("提示", "勾选的 %d 张图片均为受保护状态,请先解除保护。" % prot_n)
            else:
                messagebox.showinfo("提示", "请先勾选要移动到回收站的图片。")
            return
        msg = "将把 %d 个文件移入回收站" % len(sel)
        if prot_n:
            msg += "(%d 张受保护图片将跳过)" % prot_n
        if not messagebox.askyesno("确认移动到回收站", msg + ",继续?"):
            return
        self._log("=== 移入回收站: %d 个文件 ===" % len(sel))
        ok = fail = 0
        for it in sel:
            path = os.path.normpath(it.path)  # 统一分隔符(混合斜杠会让回收站失败)
            if it.gone or not os.path.exists(path):
                # 文件已不存在(外部删除/剪切粘贴走): 从列表移除,不算失败
                if it in self.items:
                    self.items.remove(it)
                self.opened.pop(it.path, None)
                self.cut_paths.discard(it.path)
                self._log("回收站: %s (文件已不存在,已从列表移除)" % path)
                ok += 1
                continue
            try:
                send2trash(path)
                if it in self.items:
                    self.items.remove(it)
                self.opened.pop(it.path, None)
                self.cut_paths.discard(it.path)
                self._log("回收站: %s (成功)" % it.path)
                ok += 1
            except Exception as e:
                it.status = "删除失败: %s" % e
                self._log("回收站: %s (失败: %s)" % (it.path, e))
                fail += 1
            self._set_status("移动到回收站中... %d/%d" % (ok + fail, len(sel)))
            self.update_idletasks()
        self._invalidate_sort()
        self._item_by_path = {it.path: it for it in self.items}  # 删除后重建索引
        # 操作完成自动清空勾选
        for it in self.items:
            it.checked = False
        self._build_tree()
        self._refresh_view()
        self._update_status(force=True)
        self._log("回收站完成: 成功 %d,失败 %d" % (ok, fail))
        messagebox.showinfo("移动到回收站完成",
                            "移入回收站 %d 个,失败 %d 个。\n详情见日志文件。" % (ok, fail))

    # ---------- 压缩(备份后 JPEG90% 覆盖)/恢复原图 ----------

    def _on_compress_btn(self):
        """按钮分发: 勾选的都是已压缩图片时恢复原图,否则压缩。"""
        sel = self._selected_items()
        if sel and all(it.backup for it in sel):
            self._restore_selected(sel)
        else:
            self._compress_selected()

    def _on_protect_btn(self):
        """保护按钮分发: 勾选的都是受保护图片时解除保护,否则保护。"""
        sel = self._selected_items()
        if not sel:
            messagebox.showinfo("提示", "请先勾选要保护的图片。")
            return
        if all(it.protected for it in sel):
            # 解除保护
            for it in sel:
                it.protected = False
            self._log("=== 解除保护 %d 张 ===" % len(sel))
            for it in sel:
                self._log("解除保护: %s" % it.path)
            self._set_status("已解除保护 %d 张" % len(sel))
        else:
            # 保护(含部分已保护的也重置计数)
            n = 0
            for it in sel:
                if not it.protected:
                    it.protected = True
                    n += 1
            self._log("=== 保护 %d 张 ===" % n)
            for it in sel:
                if it.protected:
                    self._log("保护: %s" % it.path)
            self._set_status("已保护 %d 张" % n)
        self.view.update_texts()   # 刷新受保护角标
        self._save_progress_async()  # 保护状态落盘
        # 操作完成自动清空勾选
        for it in self.items:
            it.checked = False
        self._refresh_view()
        self._update_status(force=True)

    def _show_protect_menu(self):
        """保护按钮右侧小三角: 附加操作下拉(压缩并保护等)。
        压缩并保护不作为按钮默认功能,只能从这里选择。"""
        menu = tk.Menu(self, tearoff=0)
        menu.add_command(label="压缩并保护", command=self._compress_and_protect)
        # 在小三角按钮下方弹出
        x = self.protect_menu_btn.winfo_rootx()
        y = self.protect_menu_btn.winfo_rooty() + self.protect_menu_btn.winfo_height()
        menu.tk_popup(x, y)

    def _compress_and_protect(self):
        """压缩选中图片,全部完成后自动给这批图片打保护标记。"""
        sel = self._selected_items()
        if not sel:
            messagebox.showinfo("提示", "请先勾选要压缩的图片。")
            return
        # 记录这批待保护的路径(压缩是异步的,完成回调里按路径套用保护)
        self._pending_protect = {os.path.normpath(it.path) for it in sel}
        self._compress_selected()

    def _restore_selected(self, sel):
        """从本程序的备份恢复已压缩的原图(后台线程,不卡界面)。"""
        pairs = [(it, it.backup) for it in sel if it.backup and os.path.exists(it.backup)]
        missing = len(sel) - len(pairs)
        if not pairs:
            messagebox.showerror("错误", "找不到备份文件(可能已被清理),无法恢复。")
            return
        msg = "将从备份恢复 %d 个文件为原图" % len(pairs)
        if missing:
            msg += "(%d 个备份缺失跳过)" % missing
        if not messagebox.askyesno("恢复原图", msg + "。继续?"):
            return
        self._set_status("恢复原图中... 0/%d" % len(pairs))
        threading.Thread(target=self._restore_worker, args=(pairs,),
                         daemon=True).start()

    def _restore_worker(self, pairs):
        lines = ["%-40s %12s" % ("文件名", "恢复结果"), "-" * 56]
        ok = fail = 0
        for n, (it, backup) in enumerate(pairs, 1):
            path = os.path.normpath(it.path)
            try:
                shutil.copy2(backup, path)  # 备份覆盖回原位置
                it.size = os.path.getsize(path)
                it.mtime = os.path.getmtime(path)
                with Image.open(path) as _im:
                    it.fmt = _im.format or it.fmt
                    it.animated = bool(getattr(_im, "is_animated", False))
                it.photo = None
                it.changed = False
                it.backup = None  # 已恢复,不再是"已压缩"状态
                self.opened.pop(it.path, None)
                lines.append("%s %12s" % (disp_pad(it.name, 40), "已恢复"))
                self._log("恢复原图: %s <- %s" % (it.path, backup))
                ok += 1
            except Exception as e:
                lines.append("%s %12s" % (disp_pad(it.name, 40), "失败(%s)" % e))
                self._log("恢复原图失败: %s (%s)" % (it.path, e))
                fail += 1
            self.q.put(("status", "恢复原图中... %d/%d" % (n, len(pairs))))
        self.q.put(("compress_done", (lines, ok, fail, 0, [], "恢复原图结果")))

    def _compress_selected(self):
        all_sel = self._selected_items()
        sel = [it for it in all_sel if not it.protected]
        prot_n = len(all_sel) - len(sel)
        if not sel:
            if prot_n:
                messagebox.showinfo("提示", "勾选的 %d 张图片均为受保护状态,请先解除保护。" % prot_n)
            else:
                messagebox.showinfo("提示", "请先勾选要压缩的图片。")
            return
        msg = ("将把 %d 个文件备份到 %s 后,以 JPEG 质量 %d%% 覆盖原文件"
               "(扩展名不变,动图/GIF 自动跳过)" % (len(sel), backup_root(), SAVE_JPEG_QUALITY))
        if prot_n:
            msg += ",%d 张受保护图片将跳过" % prot_n
        if not messagebox.askyesno("确认压缩", msg + "。继续?"):
            return
        backup_dir = os.path.join(backup_root(), datetime.now().strftime("%Y%m%d_%H%M%S"))
        try:
            os.makedirs(backup_dir, exist_ok=True)
        except OSError as e:
            messagebox.showerror("错误", "无法创建备份目录: %s" % e)
            return
        self._set_status("压缩中... 0/%d" % len(sel))
        # 后台线程压缩,进度经队列回传,界面不卡死
        threading.Thread(target=self._compress_worker, args=(sel, backup_dir),
                         daemon=True).start()

    def _compress_worker(self, sel, backup_dir):
        lines = ["%-40s %12s %12s" % ("文件名", "原始大小", "压缩后大小"), "-" * 68]
        self._log("=== 压缩(备份到 %s): %d 个文件 ===" % (backup_dir, len(sel)))
        ok = skip = fail = 0
        total_orig = total_new = 0
        bigger = []  # 压缩后反而变大的文件: (item, path, backup, orig_size, new_size)
        for it in sel:
            path = os.path.normpath(it.path)  # 统一分隔符
            tag = it.name
            if os.path.splitext(it.name)[1].lower() not in (".jpg", ".jpeg"):
                tag += "(JPEG)"  # 压成 JPEG 但扩展名不是 jpg 的,备注提示
            if it.backup:  # 本程序已压缩过(混合勾选时跳过,避免重复压缩破坏画质)
                lines.append("%s %12s" % (disp_pad(tag, 40), "跳过(已压缩)"))
                self._log("压缩: %s (跳过: 已压缩)" % it.path)
                skip += 1
                self.q.put(("status", "压缩中... %d/%d" % (ok + skip + fail, len(sel))))
                continue
            if it.gone or not os.path.exists(path):
                lines.append("%s %12s" % (disp_pad(tag, 40), "跳过(已不存在)"))
                self._log("压缩: %s (跳过: 文件已不存在)" % it.path)
                skip += 1
                self.q.put(("status", "压缩中... %d/%d" % (ok + skip + fail, len(sel))))
                continue
            if it.animated or (it.fmt or "").upper() == "GIF":
                lines.append("%s %12s" % (disp_pad(tag, 40), "跳过(动图/GIF)"))
                self._log("压缩: %s (跳过: 动图/GIF)" % it.path)
                skip += 1
                self.q.put(("status", "压缩中... %d/%d" % (ok + skip + fail, len(sel))))
                continue
            orig_size = it.size
            backup = os.path.join(backup_dir, it.name)
            if os.path.exists(backup):
                backup = os.path.join(backup_dir, "%s_%s%s" % (
                    os.path.splitext(it.name)[0], uuid.uuid4().hex[:6],
                    os.path.splitext(it.name)[1]))
            try:
                shutil.copy2(path, backup)  # 先备份原图
                with open_best_image(path) as im:
                    im.load()
                    exif = im.getexif()  # 压缩前捕获EXIF(创建新对象会丢元数据)
                    im = ImageOps.exif_transpose(im)
                    im = make_rgb_on_white(im)
                # EXIF写回: 旋转已应用到像素,Orientation重置为1防止查看器二次旋转
                exif_kw = {}
                if exif:
                    try:
                        if 0x0112 in exif:
                            exif[0x0112] = 1
                    except Exception:
                        pass
                    exif_kw["exif"] = exif
                buf = io.BytesIO()
                try:
                    im.save(buf, format="JPEG", quality=SAVE_JPEG_QUALITY,
                            optimize=True, **exif_kw)
                except Exception as exif_err:
                    # EXIF段(APP1)有64KB硬上限,相机照片内嵌缩略图常超限
                    # ("EXIF data is too long"): 裁掉缩略图重试,仍超限则只保留
                    # 关键信息,绝不因EXIF失败放弃压缩
                    self._log("压缩EXIF超限(%s),裁剪重试: %s" % (exif_err, it.path))
                    if exif_kw:
                        try:
                            exif.pop(0x0201, None)  # 裁掉内嵌缩略图(最大的元凶)
                            exif.pop(0x0202, None)
                        except Exception:
                            pass
                    try:
                        buf = io.BytesIO()
                        im.save(buf, format="JPEG", quality=SAVE_JPEG_QUALITY,
                                optimize=True, **exif_kw)
                    except Exception:
                        buf = io.BytesIO()
                        im.save(buf, format="JPEG", quality=SAVE_JPEG_QUALITY,
                                optimize=True)  # EXIF全部放弃(仅此文件)
                        self._log("压缩EXIF裁剪仍超限,已丢弃EXIF: %s" % it.path)
                data = buf.getvalue()
                with open(path, "wb") as f:  # 同名覆盖,扩展名不变
                    f.write(data)
                it.size = len(data)
                it.fmt = "JPEG"
                it.mtime = os.path.getmtime(path)
                it.photo = None  # 需重绘缩略图
                it.changed = False
                it.backup = backup  # 记录备份,支持恢复原图
                self.opened.pop(it.path, None)  # 压缩后重置外部修改监控
                lines.append("%s %12s %12s" % (disp_pad(tag, 40),
                                               fmt_size(orig_size), fmt_size(len(data))))
                self._log("压缩: %s %s -> %s (备份: %s)"
                          % (it.path, fmt_size(orig_size), fmt_size(len(data)),
                             os.path.basename(backup)))
                ok += 1
                total_orig += orig_size
                total_new += len(data)
                if len(data) > orig_size:  # 压缩后反而变大,记录待询问复原
                    bigger.append((it, path, backup, orig_size, len(data)))
                    self._log("压缩: %s 变大 %s -> %s" % (
                        it.path, fmt_size(orig_size), fmt_size(len(data))))
            except Exception as e:
                try:  # 失败恢复原图
                    if os.path.exists(backup):
                        shutil.copy2(backup, path)
                except Exception:
                    pass
                lines.append("%s %12s" % (disp_pad(tag, 40), "失败(%s)" % e))
                self._log("压缩: %s (失败: %s)" % (it.path, e))
                fail += 1
            self.q.put(("status", "压缩中... %d/%d" % (ok + skip + fail, len(sel))))
        self.q.put(("compress_done", (lines, ok, skip, fail, bigger, "压缩结果",
                                      total_orig, total_new, sel, backup_dir)))

    def _show_result(self, title, text, footer=""):
        win = tk.Toplevel(self)
        win.title(title)
        win.geometry("640x480")
        frm = ttk.Frame(win, padding=8)
        frm.pack(fill="both", expand=True)
        txt = tk.Text(frm, wrap="none", font=("Consolas", 9))
        vsb = ttk.Scrollbar(frm, orient="vertical", command=txt.yview)
        hsb = ttk.Scrollbar(frm, orient="horizontal", command=txt.xview)
        txt.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        txt.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        frm.rowconfigure(0, weight=1)
        frm.columnconfigure(0, weight=1)
        txt.insert("1.0", text + ("\n\n" + footer if footer else ""))
        txt.configure(state="disabled")
        ttk.Button(win, text="关闭", command=win.destroy).pack(pady=6)

    # ---------- 缩略图异步生成 ----------

    def _load_thumbs(self, items):
        for it in items:
            if it.photo is None:
                self.thumb_pool.submit(self._thumb_job, it.path)

    def _request_thumb(self, item):
        """缩略图懒加载入口(逐格请求,只处理当前页)。"""
        if item.photo is None:
            self.thumb_pool.submit(self._thumb_job, item.path)

    def _thumb_job(self, path):
        try:
            pil = make_thumb(path, self.view.thumb_box)
            self.q.put(("thumb", (path, pil)))
        except Exception:
            pass

    # ---------- 退出 ----------

    def _on_close(self):
        self.stop_flag = True  # 通知所有后台线程停止
        if self._progress_timer is not None:
            self.after_cancel(self._progress_timer)
        if self.items:
            self._save_progress()  # 退出前保存进度
            self._log("程序退出,进度已保存")
        self._save_config()
        self.thumb_pool.shutdown(wait=False)
        # 等待分析线程退出(最多3秒),防止进程挂起
        if self._analysis_thread is not None and self._analysis_thread.is_alive():
            self._analysis_thread.join(timeout=3)
        self.destroy()


def main():
    app = App()
    app.mainloop()


if __name__ == "__main__":
    main()
