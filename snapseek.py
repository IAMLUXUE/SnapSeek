# -*- coding: utf-8 -*-
"""
SnapSeek —— 截图贴图 + 文件速查 + 录屏 桌面小工具（Windows / 单文件 / 纯标准库）

功能
  · 全局热键截图（首选 F1）：框选区域 -> 自动复制到剪贴板 + 生成置顶贴图窗口
  · 录屏（首选 F2）：拖动框选区域或按 Enter 全屏 -> 3 秒倒计时 -> H.264 MP4 录制，
        支持暂停/继续/停止，保存到 用户目录\Videos\SnapSeek（第一版无系统声音）
  · 截图层（Snipaste 风格）：
        - 悬停自动识别鼠标下顶层窗口并高亮，单击选中整窗，也可拖动任意框选
        - 放大镜 + 取色器：实时显示光标处像素网格、HEX/RGB，按 C 复制色值
        - 框选后进入标注：矩形 / 椭圆 / 箭头 / 画笔 / 荧光笔 / 马赛克 / 文字 / 橡皮擦，
          浅色圆角图标工具条（悬停显示名称、选中态高亮），支持撤销/重做/清空，
          图钉=贴图，另有复制 / 保存 / 取消（Enter=贴图，Esc=返回框选，Ctrl+Z=撤销，Ctrl+Y=重做）
  · 贴图窗口：拖动移动、滚轮缩放、Ctrl+滚轮调不透明度、右键菜单（复制/另存/水平翻转/
        垂直翻转/顺时针旋转 90°/关闭）、双击复制并关闭、Ctrl+C、Ctrl+S、Esc
  · 搜索面板（双击 Ctrl 呼出，低级键盘钩子）：输入名字片段实时搜索本机文件
        Enter 打开 / Ctrl+Enter 打开所在位置 / Shift+Enter 复制路径 /
        Alt+Enter 复制文件本体(可在资源管理器粘贴) / Esc 收起
  · 搜索面板（Listary 风格，极简界面）：
        - 空输入时只显示一个搜索框，不显示命令列表、底栏提示、索引状态；输入后才在下方展开结果列表
        - 输入算术表达式实时出结果，Enter 复制
        - 输入应用名片段模糊匹配开始菜单应用与内置启动项（如 cmd/calc/记事本）直接启动
  · 后台常驻：启动后最小化到系统托盘（右下角通知区域），左键托盘图标开关搜索面板，
        右键菜单可 打开搜索 / 立即截图 / 退出；首次启动弹气泡提示
  · 后台 SQLite 索引：首次全量建立，之后按目录 mtime_ns 增量更新；运行期间用
        ReadDirectoryChangesW 监听文件变化，只重扫变化目录，新增/删除文件免重启即可搜索
  · 热键自动降级：首选组合被其他程序占用时按候选表依次尝试，实际生效的组合写入日志

技术实现
  · 抓屏：ctypes 调用 GDI BitBlt（32 位 DIB Section）得到 BGRA 像素
  · 编码：手写 PNG 编码器（zlib + CRC32，RGB 24 位），Tk 8.6 的 PhotoImage 可直接解码
  · 标注：Tk Canvas 矢量实时预览，完成时用纯 Python 像素运算光栅化到 RGB 缓冲；
        文字标注用 GDI DrawTextW 生成抗锯齿灰度遮罩后混色；工具条图标为 Canvas 细线矢量自绘
  · 贴图输出：独立分层显示窗口 UpdateLayeredWindow 原子提交位置/尺寸/像素/透明度，Tk 窗口作输入层
  · 热键：独立线程 RegisterHotKey + GetMessage 消息循环，事件经 queue 投递回 Tk 主循环
  · 双击 Ctrl：同一线程安装 WH_KEYBOARD_LL 低级键盘钩子识别连续两次 Ctrl 松开
  · 跨进程控制：命名事件（Show / Shot / Quit）+ 命名互斥体保证单实例

命令行
  python snapseek.py            启动（后台常驻，无窗口）
  python snapseek.py --find     呼出搜索面板
  python snapseek.py --shot     立即截图
  python snapseek.py --record   开始/停止录屏
  python snapseek.py --quit     退出正在运行的实例
  python snapseek.py --selftest 运行组件自检
"""
from __future__ import annotations

import array
import ast
import bisect
import ctypes
import ctypes.wintypes as wt
import json
import logging
import math
import os
import queue
import re
import sqlite3
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
import winreg
import zlib
from pathlib import Path

import tkinter as tk
import tkinter.font as tkfont

# ==========================================================================
# 常量与配置
# ==========================================================================
APP_NAME = "SnapSeek"

# 全局热键候选表：(动作 id, [(修饰键, 虚拟键码), ...])，按顺序尝试，取第一个注册成功的
# HK_FIND_ID 留空：搜索面板只由“双击 Ctrl”低级键盘钩子呼出，不占用全局组合键
HK_SHOT_ID = 1
HK_FIND_ID = 2
HK_REC_ID = 3
MOD_ALT = 0x0001
MOD_CONTROL = 0x0002
MOD_SHIFT = 0x0004
MOD_NOREPEAT = 0x4000
VK_F1 = 0x70
VK_F2 = 0x71
HOTKEY_PREFS = [
    (HK_SHOT_ID, [
        (MOD_NOREPEAT, VK_F1),
        (MOD_CONTROL | MOD_ALT | MOD_NOREPEAT, ord("S")),
        (MOD_CONTROL | MOD_SHIFT | MOD_NOREPEAT, ord("S")),
        (MOD_ALT | MOD_SHIFT | MOD_NOREPEAT, ord("S")),
        (MOD_CONTROL | MOD_ALT | MOD_NOREPEAT, ord("X")),
    ]),
    (HK_FIND_ID, []),
    (HK_REC_ID, [
        (MOD_NOREPEAT, VK_F2),
        (MOD_CONTROL | MOD_ALT | MOD_NOREPEAT, ord("R")),
        (MOD_CONTROL | MOD_SHIFT | MOD_NOREPEAT, ord("R")),
    ]),
]

DATA_DIR = Path(os.environ.get("LOCALAPPDATA") or Path.home()) / APP_NAME
DB_PATH = DATA_DIR / "index.db"
LOG_PATH = DATA_DIR / "snapseek.log"
SETTINGS_PATH = DATA_DIR / "settings.json"
SHOT_DIR = Path.home() / "Pictures" / APP_NAME
REC_DIR = Path.home() / "Videos" / APP_NAME

# 用户设置默认值（可被 settings.json 覆盖）
DEFAULT_SETTINGS = {
    "hotkey_shot": "F1",
    "hotkey_rec": "F2",
    "audio_system": True,
    "audio_mic": True,
    "camera_pip": True,
}
HK_SETTINGS_ID = 4

# 跨进程事件 / 单实例互斥体名称
EV_SHOW, EV_SHOT, EV_REC, EV_QUIT, EV_SETTINGS = (
    "Local\\SnapSeek_Show",
    "Local\\SnapSeek_Shot",
    "Local\\SnapSeek_Rec",
    "Local\\SnapSeek_Quit",
    "Local\\SnapSeek_Settings",
)
EVENT_IDS = [
    (EV_SHOW, 101), (EV_SHOT, 102), (EV_REC, 104),
    (EV_QUIT, 103), (EV_SETTINGS, 105),
]
MUTEX_NAME = "Local\\SnapSeek_Single"
ERROR_ALREADY_EXISTS = 183

# 配色
C_BG = "#1e1f22"
C_FG = "#e6e6e6"
C_FG_DIM = "#9aa0a6"
C_ACCENT = "#3b82f6"
C_SEP = "#34363c"

WM_HOTKEY = 0x0312
CF_UNICODETEXT = 13
CF_DIB = 8
CF_HDROP = 15
GMEM_MOVEABLE = 0x0002
SRCCOPY = 0x00CC0020
CAPTUREBLT = 0x40000000

# 顶层窗口枚举 / 低级键盘钩子相关常量
GWL_EXSTYLE = -20
WS_EX_TOOLWINDOW = 0x00000080
GW_HWNDNEXT = 2
WH_KEYBOARD_LL = 13
WM_KEYDOWN = 0x0100
WM_KEYUP = 0x0101
WM_SYSKEYDOWN = 0x0104
WM_SYSKEYUP = 0x0105
VK_CONTROL = 0x11
VK_LCONTROL = 0xA2
VK_RCONTROL = 0xA3
DOUBLE_CTRL_INTERVAL = 0.45  # 秒：连续两次松开 Ctrl 的最大间隔

# 最近打开记录（Listary 风格）
RECENT_PATH = DATA_DIR / "recent.json"
RECENT_MAX = 20

# 标注工具 / 操作按钮 / 调色板（Snipaste 风格）
ANN_TOOLS = [
    ("rect", "矩形"), ("ellipse", "椭圆"), ("line", "直线"), ("arrow", "箭头"), ("pen", "画笔"),
    ("marker", "荧光笔"), ("mosaic", "马赛克"), ("text", "文字"), ("eraser", "橡皮擦"),
]
ANN_ACTIONS = [
    ("undo", "撤销"), ("redo", "重做"), ("clear", "清空"),
    ("cancel", "取消"), ("pin", "贴图"), ("copy", "复制"), ("save", "保存"),
]
ANN_COLORS = ["#f5222d", "#fa8c16", "#fadb14", "#52c41a", "#1890ff", "#ffffff", "#000000"]
ANN_COLOR_NAMES = {
    "#f5222d": "红色", "#fa8c16": "橙色", "#fadb14": "黄色", "#52c41a": "绿色",
    "#1890ff": "蓝色", "#ffffff": "白色", "#000000": "黑色",
}
ANN_WIDTH = {"rect": 3, "ellipse": 3, "line": 3, "arrow": 3, "pen": 3, "marker": 14}
ANN_TEXT_SIZE = 18       # 文字标注字号（像素，负高度传给 Tk / LOGFONT）
ANN_FONT_FACE = "Microsoft YaHei UI"
ANN_ERASER_R = 10        # 橡皮擦命中半径（像素）
SEL_MIN = 12             # 标注阶段调整选区时的最小宽高（像素）
_RESIZE_CURSORS = {"n": "size_ns", "s": "size_ns", "e": "size_we", "w": "size_we",
                   "nw": "size_nw_se", "se": "size_nw_se", "ne": "size_ne_sw", "sw": "size_ne_sw"}
MOSAIC_BLOCK = 12

# 标注工具条外观：浅色圆角底板 + 细线图标（自绘矢量，不依赖图片资源）
TB_KEY = "#FF00FE"        # 透明色键：圆角外的四角透出下层画面
TB_BG = "#F4F5F7"
TB_BORDER = "#D8DCE3"
TB_SEP = "#DEE2E8"
TB_ICON = "#3A3F47"
TB_ICON_DIS = "#C3C8D0"
TB_ICON_ACT = "#FFFFFF"
TB_PILL_ACT = "#3B82F6"
TB_PILL_HOVER = "#E5E9F0"
TB_H = 42                 # 工具条高度（像素）

# 放大镜 / 取色器参数
LOUPE_HALF = 8            # 光标周围取 (2*HALF+1)^2 像素
LOUPE_CELL = 6            # 每个源像素放大为 6x6
LOUPE_VIEW = LOUPE_HALF * 2 + 1
LOUPE_SIZE = LOUPE_VIEW * LOUPE_CELL
LOUPE_TEXT_W = 182        # 放大镜底栏宽度：容纳 '#FFFFFF (255,255,255)'（实测文本约 170px）
LOUPE_IMG_X = (LOUPE_TEXT_W - LOUPE_SIZE) // 2
LOUPE_INFO_H = 20

# Listary 风格：内置启动命令
LAUNCHERS = [
    ("命令提示符", "cmd 终端 命令提示符", ["cmd.exe"]),
    ("PowerShell", "powershell pwsh 终端", ["powershell.exe"]),
    ("计算器", "calc 计算器", ["calc.exe"]),
    ("记事本", "notepad 记事本", ["notepad.exe"]),
    ("画图", "mspaint 画图", ["mspaint.exe"]),
    ("任务管理器", "taskmgr 任务管理器", ["taskmgr.exe"]),
    ("控制面板", "control 控制面板", ["control.exe"]),
    ("资源管理器", "explorer 资源管理器 文件管理器", ["explorer.exe"]),
    ("注册表编辑器", "regedit 注册表", ["regedit.exe"]),
]
_CALC_RE = re.compile(r"^[\d\s+\-*/().%]+$")

# 索引时跳过的目录名（小写比较）与以这些字符开头的目录
SKIP_DIR_NAMES = {
    "windows", "program files", "program files (x86)", "programdata",
    "$recycle.bin", "system volume information", "appdata", "node_modules",
    "site-packages", "__pycache__", "venv", "recovery", "perflogs",
    "msocache", "windows.old", "onedrivetemp",
}

# ==========================================================================
# Win32 API 原型声明
# ==========================================================================
user32 = ctypes.WinDLL("user32", use_last_error=True)
gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

c_void = ctypes.c_void_p
c_int = ctypes.c_int
c_uint = ctypes.c_uint

# --- GDI 抓屏 ---
user32.GetDC.restype = c_void
user32.GetDC.argtypes = [c_void]
user32.ReleaseDC.argtypes = [c_void, c_void]
user32.SetWindowPos.argtypes = [c_void, c_void, c_int, c_int, c_int, c_int, c_uint]
user32.SetWindowPos.restype = wt.BOOL
user32.ValidateRect.argtypes = [c_void, c_void]
user32.ValidateRect.restype = wt.BOOL
user32.GetClientRect.argtypes = [c_void, ctypes.POINTER(wt.RECT)]
user32.GetClientRect.restype = wt.BOOL
WDA_EXCLUDEFROMCAPTURE = 0x00000011
user32.SetWindowDisplayAffinity.argtypes = [c_void, wt.DWORD]
user32.SetWindowDisplayAffinity.restype = wt.BOOL


class PAINTSTRUCT(ctypes.Structure):
    _fields_ = [
        ("hdc", c_void),
        ("fErase", wt.BOOL),
        ("rcPaint", wt.RECT),
        ("fRestore", wt.BOOL),
        ("fIncUpdate", wt.BOOL),
        ("rgbReserved", ctypes.c_ubyte * 32),
    ]


WNDPROC = ctypes.WINFUNCTYPE(ctypes.c_ssize_t, c_void, wt.UINT, wt.WPARAM, wt.LPARAM)
user32.BeginPaint.argtypes = [c_void, ctypes.POINTER(PAINTSTRUCT)]
user32.BeginPaint.restype = c_void
user32.EndPaint.argtypes = [c_void, ctypes.POINTER(PAINTSTRUCT)]
user32.EndPaint.restype = wt.BOOL
user32.CallWindowProcW.argtypes = [c_void, c_void, wt.UINT, wt.WPARAM, wt.LPARAM]
user32.CallWindowProcW.restype = ctypes.c_ssize_t
if hasattr(user32, "SetWindowLongPtrW"):
    user32.SetWindowLongPtrW.argtypes = [c_void, c_int, c_void]
    user32.SetWindowLongPtrW.restype = c_void
    _set_wndproc = user32.SetWindowLongPtrW
else:
    user32.SetWindowLongW.argtypes = [c_void, c_int, ctypes.c_long]
    user32.SetWindowLongW.restype = ctypes.c_long
    _set_wndproc = user32.SetWindowLongW
GWLP_WNDPROC = -4
WM_ERASEBKGND = 0x0014
WM_PAINT = 0x000F
WM_MOVE = 0x0003
WM_SIZE = 0x0005
WM_WINDOWPOSCHANGED = 0x0047
RDW_INVALIDATE = 0x0001
RDW_UPDATENOW = 0x0100
RDW_NOERASE = 0x0020
HWND_TOPMOST = -1
SWP_NOMOVE = 0x0002
SWP_NOZORDER = 0x0004
SWP_NOACTIVATE = 0x0010
SWP_NOERASE = 0x0080
HALFTONE_MODE = 4
COLORONCOLOR_MODE = 3
gdi32.CreateCompatibleDC.restype = c_void
gdi32.CreateCompatibleDC.argtypes = [c_void]
gdi32.CreateDIBSection.restype = c_void
gdi32.CreateDIBSection.argtypes = [c_void, c_void, c_uint, ctypes.POINTER(c_void), c_void, wt.DWORD]
gdi32.SelectObject.restype = c_void
gdi32.SelectObject.argtypes = [c_void, c_void]
gdi32.BitBlt.argtypes = [c_void, c_int, c_int, c_int, c_int, c_void, c_int, c_int, wt.DWORD]
gdi32.StretchBlt.argtypes = [c_void, c_int, c_int, c_int, c_int, c_void, c_int, c_int, c_int, c_int, wt.DWORD]
gdi32.StretchBlt.restype = wt.BOOL
gdi32.SetStretchBltMode.argtypes = [c_void, c_int]
gdi32.SetStretchBltMode.restype = c_int
gdi32.SetBrushOrgEx.argtypes = [c_void, c_int, c_int, c_void]
gdi32.SetBrushOrgEx.restype = wt.BOOL
gdi32.DeleteObject.argtypes = [c_void]
gdi32.DeleteDC.argtypes = [c_void]
gdi32.GetDeviceCaps.argtypes = [c_void, c_int]
gdi32.GetDeviceCaps.restype = c_int

# --- 热键 / 消息 / 屏幕 ---
user32.RegisterHotKey.argtypes = [c_void, c_int, wt.UINT, wt.UINT]
user32.RegisterHotKey.restype = wt.BOOL
user32.UnregisterHotKey.argtypes = [c_void, c_int]
user32.GetMessageW.argtypes = [ctypes.POINTER(wt.MSG), c_void, wt.UINT, wt.UINT]
user32.GetMessageW.restype = c_int
user32.PeekMessageW.argtypes = [ctypes.POINTER(wt.MSG), c_void, wt.UINT, wt.UINT, wt.UINT]
user32.PeekMessageW.restype = wt.BOOL
user32.GetSystemMetrics.argtypes = [c_int]
user32.GetSystemMetrics.restype = c_int
kernel32.GetDriveTypeW.argtypes = [wt.LPCWSTR]
kernel32.GetDriveTypeW.restype = wt.UINT
kernel32.GetLogicalDrives.restype = wt.DWORD
user32.SetProcessDPIAware.restype = wt.BOOL
try:
    user32.GetDpiForSystem.restype = wt.UINT
except AttributeError:
    pass

# --- 剪贴板 ---
user32.OpenClipboard.argtypes = [c_void]
user32.OpenClipboard.restype = wt.BOOL
user32.EmptyClipboard.restype = wt.BOOL
user32.SetClipboardData.argtypes = [wt.UINT, c_void]
user32.SetClipboardData.restype = c_void
user32.CloseClipboard.restype = wt.BOOL
user32.RegisterClipboardFormatW.argtypes = [wt.LPCWSTR]
user32.RegisterClipboardFormatW.restype = wt.UINT
kernel32.GlobalAlloc.argtypes = [wt.UINT, ctypes.c_size_t]
kernel32.GlobalAlloc.restype = c_void
kernel32.GlobalLock.argtypes = [c_void]
kernel32.GlobalLock.restype = c_void
kernel32.GlobalUnlock.argtypes = [c_void]
kernel32.GlobalUnlock.restype = wt.BOOL

# --- 命名事件 / 互斥体 ---
kernel32.CreateEventW.argtypes = [c_void, wt.BOOL, wt.BOOL, wt.LPCWSTR]
kernel32.CreateEventW.restype = c_void
kernel32.SetEvent.argtypes = [c_void]
kernel32.SetEvent.restype = wt.BOOL
kernel32.WaitForMultipleObjects.argtypes = [wt.DWORD, ctypes.POINTER(c_void), wt.BOOL, wt.DWORD]
kernel32.WaitForMultipleObjects.restype = wt.DWORD
kernel32.CreateMutexW.argtypes = [c_void, wt.BOOL, wt.LPCWSTR]
kernel32.CreateMutexW.restype = c_void
kernel32.CloseHandle.argtypes = [c_void]
kernel32.CloseHandle.restype = wt.BOOL

# --- 目录变化监听（ReadDirectoryChangesW） ---
FILE_LIST_DIRECTORY = 0x0001
FILE_SHARE_READ = 0x00000001
FILE_SHARE_WRITE = 0x00000002
FILE_SHARE_DELETE = 0x00000004
OPEN_EXISTING = 3
FILE_FLAG_BACKUP_SEMANTICS = 0x02000000
FILE_NOTIFY_CHANGE_FILE_NAME = 0x00000001
FILE_NOTIFY_CHANGE_DIR_NAME = 0x00000002
ERROR_OPERATION_ABORTED = 995
ERROR_NOTIFY_ENUM_DIR = 1022
FILE_ACTION_ADDED = 1
FILE_ACTION_REMOVED = 2
FILE_ACTION_MODIFIED = 3
FILE_ACTION_RENAMED_OLD_NAME = 4
FILE_ACTION_RENAMED_NEW_NAME = 5
kernel32.CreateFileW.argtypes = [
    wt.LPCWSTR, wt.DWORD, wt.DWORD, c_void, wt.DWORD, wt.DWORD, c_void,
]
kernel32.CreateFileW.restype = c_void
kernel32.ReadDirectoryChangesW.argtypes = [
    c_void, c_void, wt.DWORD, wt.BOOL, wt.DWORD,
    ctypes.POINTER(wt.DWORD), c_void, c_void,
]
kernel32.ReadDirectoryChangesW.restype = wt.BOOL
kernel32.CancelIoEx.argtypes = [c_void, c_void]
kernel32.CancelIoEx.restype = wt.BOOL

# --- 顶层窗口枚举（悬停检测窗口区域） ---
user32.GetTopWindow.argtypes = [c_void]
user32.GetTopWindow.restype = c_void
user32.GetWindow.argtypes = [c_void, wt.UINT]
user32.GetWindow.restype = c_void
user32.IsWindowVisible.argtypes = [c_void]
user32.IsWindowVisible.restype = wt.BOOL
user32.IsIconic.argtypes = [c_void]
user32.IsIconic.restype = wt.BOOL
user32.GetWindowLongW.argtypes = [c_void, c_int]
user32.GetWindowLongW.restype = ctypes.c_long
user32.SetWindowLongW.argtypes = [c_void, c_int, ctypes.c_long]
user32.SetWindowLongW.restype = ctypes.c_long
user32.GetWindowRect.argtypes = [c_void, ctypes.POINTER(wt.RECT)]
user32.GetWindowRect.restype = wt.BOOL
user32.GetWindowThreadProcessId.argtypes = [c_void, ctypes.POINTER(wt.DWORD)]
user32.GetWindowThreadProcessId.restype = wt.DWORD
user32.RedrawWindow.argtypes = [c_void, ctypes.POINTER(wt.RECT), c_void, wt.UINT]
user32.RedrawWindow.restype = wt.BOOL
user32.WindowFromPoint.argtypes = [wt.POINT]
user32.WindowFromPoint.restype = c_void
user32.GetAncestor.argtypes = [c_void, wt.UINT]
user32.GetAncestor.restype = c_void

# --- 低级键盘钩子（双击 Ctrl 呼出面板） ---
LRESULT = ctypes.c_ssize_t
HOOKPROC = ctypes.WINFUNCTYPE(LRESULT, c_int, wt.WPARAM, wt.LPARAM)
user32.SetWindowsHookExW.argtypes = [c_int, HOOKPROC, c_void, wt.DWORD]
user32.SetWindowsHookExW.restype = c_void
user32.CallNextHookEx.argtypes = [c_void, c_int, wt.WPARAM, wt.LPARAM]
user32.CallNextHookEx.restype = LRESULT
user32.UnhookWindowsHookEx.argtypes = [c_void]
user32.UnhookWindowsHookEx.restype = wt.BOOL

# --- 系统托盘图标（Shell_NotifyIconW） ---
shell32 = ctypes.WinDLL("shell32", use_last_error=True)
WNDPROC = ctypes.WINFUNCTYPE(LRESULT, c_void, c_uint, wt.WPARAM, wt.LPARAM)

NIM_ADD = 0x00000000
NIM_DELETE = 0x00000002
NIF_MESSAGE = 0x00000001
NIF_ICON = 0x00000002
NIF_TIP = 0x00000004
NIF_INFO = 0x00000010
NIIF_INFO = 0x00000001
WM_TRAY_CALLBACK = 0x8001       # WM_APP + 1
WM_LBUTTONUP = 0x0202
WM_LBUTTONDBLCLK = 0x0203
WM_RBUTTONUP = 0x0205
WM_CONTEXTMENU = 0x007B
WM_CLOSE = 0x0010
WM_DESTROY = 0x0002
MF_STRING = 0x00000000
MF_CHECKED = 0x00000008
MF_SEPARATOR = 0x00000800
TPM_RIGHTBUTTON = 0x0002
TPM_RETURNCMD = 0x0100
TPM_NONOTIFY = 0x0080
IMAGE_ICON = 1
LR_LOADFROMFILE = 0x0010
IDI_APPLICATION = 32512
TRAY_UID = 1
WM_TIMER = 0x0113
TRAY_RETRY_TIMER_ID = 1
TRAY_RETRY_MS = 2000


class GUID(ctypes.Structure):
    _fields_ = [
        ("Data1", wt.DWORD), ("Data2", wt.WORD), ("Data3", wt.WORD),
        ("Data4", ctypes.c_ubyte * 8),
    ]

    def __init__(self, s: str | None = None):
        super().__init__()
        if s:
            a, b, c, d, e = s.split("-")
            self.Data1 = int(a, 16)
            self.Data2 = int(b, 16)
            self.Data3 = int(c, 16)
            for i, v in enumerate(bytes.fromhex(d + e)):
                self.Data4[i] = v


class NOTIFYICONDATAW(ctypes.Structure):
    _fields_ = [
        ("cbSize", wt.DWORD),
        ("hWnd", c_void),
        ("uID", wt.UINT),
        ("uFlags", wt.UINT),
        ("uCallbackMessage", wt.UINT),
        ("hIcon", c_void),
        ("szTip", wt.WCHAR * 128),
        ("dwState", wt.DWORD),
        ("dwStateMask", wt.DWORD),
        ("szInfo", wt.WCHAR * 256),
        ("uVersion", wt.UINT),
        ("szInfoTitle", wt.WCHAR * 64),
        ("dwInfoFlags", wt.DWORD),
        ("guidItem", GUID),
        ("hBalloonIcon", c_void),
    ]


class WNDCLASSEXW(ctypes.Structure):
    _fields_ = [
        ("cbSize", wt.UINT), ("style", wt.UINT), ("lpfnWndProc", WNDPROC),
        ("cbClsExtra", c_int), ("cbWndExtra", c_int), ("hInstance", c_void),
        ("hIcon", c_void), ("hCursor", c_void), ("hbrBackground", c_void),
        ("lpszMenuName", wt.LPCWSTR), ("lpszClassName", wt.LPCWSTR),
        ("hIconSm", c_void),
    ]


shell32.Shell_NotifyIconW.argtypes = [wt.DWORD, ctypes.POINTER(NOTIFYICONDATAW)]
shell32.Shell_NotifyIconW.restype = wt.BOOL
kernel32.GetModuleHandleW.argtypes = [wt.LPCWSTR]
kernel32.GetModuleHandleW.restype = c_void
user32.RegisterClassExW.argtypes = [ctypes.POINTER(WNDCLASSEXW)]
user32.RegisterClassExW.restype = wt.ATOM
user32.CreateWindowExW.argtypes = [
    wt.DWORD, wt.LPCWSTR, wt.LPCWSTR, wt.DWORD, c_int, c_int, c_int, c_int,
    c_void, c_void, c_void, c_void,
]
user32.CreateWindowExW.restype = c_void
user32.DefWindowProcW.argtypes = [c_void, wt.UINT, wt.WPARAM, wt.LPARAM]
user32.DefWindowProcW.restype = LRESULT
user32.DestroyWindow.argtypes = [c_void]
user32.DestroyWindow.restype = wt.BOOL
user32.LoadImageW.argtypes = [c_void, wt.LPCWSTR, wt.UINT, c_int, c_int, wt.UINT]
user32.LoadImageW.restype = c_void
user32.LoadIconW.argtypes = [c_void, c_void]
user32.RegisterWindowMessageW.argtypes = [wt.LPCWSTR]
user32.RegisterWindowMessageW.restype = wt.UINT
user32.SetTimer.argtypes = [c_void, ctypes.c_size_t, wt.UINT, c_void]
user32.SetTimer.restype = ctypes.c_size_t
user32.KillTimer.argtypes = [c_void, ctypes.c_size_t]
user32.KillTimer.restype = wt.BOOL

# --- 贴图分层显示窗口（UpdateLayeredWindow 原子提交几何 + 像素 + 透明度） ---
class BLENDFUNCTION(ctypes.Structure):
    _fields_ = [
        ("BlendOp", ctypes.c_ubyte), ("BlendFlags", ctypes.c_ubyte),
        ("SourceConstantAlpha", ctypes.c_ubyte), ("AlphaFormat", ctypes.c_ubyte),
    ]


class SIZE_T(ctypes.Structure):
    _fields_ = [("cx", c_int), ("cy", c_int)]


WS_EX_LAYERED = 0x00080000
WS_EX_TRANSPARENT = 0x00000020
WS_EX_TOPMOST = 0x00000008
WS_EX_TOOLWINDOW = 0x00000080
WS_EX_NOACTIVATE = 0x08000000
WS_POPUP = 0x80000000
WS_VISIBLE = 0x10000000
ULW_ALPHA = 0x00000002
AC_SRC_OVER = 0
HTTRANSPARENT = -1
WM_NCHITTEST = 0x0084
SWP_NOSIZE = 0x0001
user32.UpdateLayeredWindow.argtypes = [
    c_void, c_void, ctypes.POINTER(wt.POINT), ctypes.POINTER(SIZE_T), c_void,
    ctypes.POINTER(wt.POINT), wt.DWORD, ctypes.POINTER(BLENDFUNCTION), wt.DWORD,
]
user32.UpdateLayeredWindow.restype = wt.BOOL

_LAYER_CLASS_NAME = "SnapSeekPinLayerWnd"
_LAYER_WNDPROC = None
_LAYER_CLASS_ATOM = 0
# 分层显示窗口 hwnd -> 键盘回调 fn(vk) -> 是否已处理：分层窗口一旦成为前台（如外部程序对其
# 真实键盘消息，PostMessage 转发的 WM_KEYDOWN 不会触发 Tk 绑定，所以由贴图自己解释组合键。
# 回调在窗口过程内执行，只允许纯 Python/Win32 操作，不能直接调用 tkinter（会破坏 GIL 状态），
# 命中后仅入队，由贴图在 Tk 定时器里取出执行。
_LAYER_KEY_HANDLERS = {}
_LAYER_KEY_QUEUE = []


def _layer_wndproc(hwnd, msg, wparam, lparam):
    """分层显示窗口过程：不参与 GDI 绘制，鼠标命中直接穿透给下方 Tk 输入窗口。

    WM_PAINT 不能直接返回 0 而不校验无效区：否则系统会持续重投 WM_PAINT，
    把本线程消息队列灌满造成主循环空转。交回 DefaultWindowProc 由系统完成校验。
    """
    if msg == WM_NCHITTEST:
        return HTTRANSPARENT
    if msg == WM_ERASEBKGND:
        return 1
    if msg in (0x0100, 0x0104):  # WM_KEYDOWN / WM_SYSKEYDOWN
        fn = _LAYER_KEY_HANDLERS.get(int(hwnd or 0))
        if fn is not None:
            try:
                if fn(int(wparam or 0) & 0xFFFF):
                    return 0
            except Exception:
                pass
    return user32.DefWindowProcW(hwnd, msg, wparam, lparam)


def ensure_layer_class() -> bool:
    global _LAYER_WNDPROC, _LAYER_CLASS_ATOM
    if _LAYER_CLASS_ATOM:
        return True
    _LAYER_WNDPROC = WNDPROC(_layer_wndproc)
    wc = WNDCLASSEXW()
    wc.cbSize = ctypes.sizeof(WNDCLASSEXW)
    wc.lpfnWndProc = _LAYER_WNDPROC
    wc.hInstance = kernel32.GetModuleHandleW(None)
    wc.lpszClassName = _LAYER_CLASS_NAME
    atom = user32.RegisterClassExW(ctypes.byref(wc))
    if not atom:
        err = ctypes.get_last_error()
        if err != 1410:  # ERROR_CLASS_ALREADY_EXISTS（同类重复注册）
            logging.warning("注册贴图分层窗口类失败 err=%s", err)
            return False
        _LAYER_CLASS_ATOM = 1
    else:
        _LAYER_CLASS_ATOM = atom
    return True


def create_layer_window(x: int, y: int, w: int, h: int) -> int:
    """创建贴图显示用分层顶层窗口：置顶、不抢焦点、鼠标穿透（命中交给下方 Tk 窗口）。"""
    if not ensure_layer_class():
        return 0
    hinst = kernel32.GetModuleHandleW(None)
    ex = (WS_EX_LAYERED | WS_EX_TOPMOST | WS_EX_TRANSPARENT
          | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE)
    return user32.CreateWindowExW(ex, _LAYER_CLASS_NAME, APP_NAME, WS_POPUP | WS_VISIBLE,
                                  x, y, w, h, None, None, hinst, None) or 0
user32.LoadIconW.restype = c_void
user32.CreatePopupMenu.restype = c_void
user32.AppendMenuW.argtypes = [c_void, wt.UINT, ctypes.c_size_t, wt.LPCWSTR]
user32.AppendMenuW.restype = wt.BOOL
user32.TrackPopupMenu.argtypes = [c_void, wt.UINT, c_int, c_int, c_int, c_void, c_void]
user32.TrackPopupMenu.restype = c_int
user32.DestroyMenu.argtypes = [c_void]
user32.SetForegroundWindow.argtypes = [c_void]
user32.SetForegroundWindow.restype = wt.BOOL
user32.BringWindowToTop.argtypes = [c_void]
user32.BringWindowToTop.restype = wt.BOOL
user32.AttachThreadInput.argtypes = [wt.DWORD, wt.DWORD, wt.BOOL]
user32.AttachThreadInput.restype = wt.BOOL
user32.GetForegroundWindow.argtypes = []
user32.GetForegroundWindow.restype = c_void
user32.GetWindowThreadProcessId.argtypes = [c_void, ctypes.POINTER(wt.DWORD)]
user32.GetWindowThreadProcessId.restype = wt.DWORD
user32.PostMessageW.argtypes = [c_void, wt.UINT, wt.WPARAM, wt.LPARAM]
user32.PostThreadMessageW.argtypes = [wt.DWORD, wt.UINT, wt.WPARAM, wt.LPARAM]
user32.PostThreadMessageW.restype = wt.BOOL
WM_QUIT = 0x0012
user32.GetCursorPos.argtypes = [ctypes.POINTER(wt.POINT)]
user32.GetCursorPos.restype = wt.BOOL
user32.MonitorFromPoint.argtypes = [wt.POINT, wt.DWORD]
user32.MonitorFromPoint.restype = c_void
user32.GetMonitorInfoW.argtypes = [c_void, c_void]
user32.GetMonitorInfoW.restype = wt.BOOL
user32.PostQuitMessage.argtypes = [c_int]
user32.TranslateMessage.argtypes = [ctypes.POINTER(wt.MSG)]
user32.DispatchMessageW.argtypes = [ctypes.POINTER(wt.MSG)]
user32.DispatchMessageW.restype = LRESULT


class KBDLLHOOKSTRUCT(ctypes.Structure):
    _fields_ = [
        ("vkCode", wt.DWORD), ("scanCode", wt.DWORD), ("flags", wt.DWORD),
        ("time", wt.DWORD), ("dwExtraInfo", ctypes.c_size_t),
    ]


try:
    dwmapi = ctypes.WinDLL("dwmapi")
    dwmapi.DwmGetWindowAttribute.argtypes = [c_void, wt.DWORD, c_void, wt.DWORD]
    dwmapi.DwmGetWindowAttribute.restype = ctypes.c_long
    dwmapi.DwmFlush.argtypes = []
    dwmapi.DwmFlush.restype = ctypes.c_long
except OSError:
    dwmapi = None

RDW_INVALIDATE = 0x0001
RDW_ERASE = 0x0004
RDW_ALLCHILDREN = 0x0080
RDW_UPDATENOW = 0x0100
RDW_ERASENOW = 0x0200
RDW_FRAME = 0x0400
RDW_FLAGS_REDRAW = RDW_INVALIDATE | RDW_ERASE | RDW_ALLCHILDREN | RDW_UPDATENOW


def activate_top_window(hwnd: int) -> None:
    """让无边框置顶窗口真正拿到前台焦点（处理 Windows 前台锁），保证 Esc/C 等键即时可用。"""
    if not hwnd:
        return
    try:
        cur = user32.GetForegroundWindow()
        cur_tid = user32.GetWindowThreadProcessId(cur, None) if cur else 0
        my_tid = kernel32.GetCurrentThreadId()
        attached = False
        if cur_tid and cur_tid != my_tid:
            attached = bool(user32.AttachThreadInput(my_tid, cur_tid, True))
        user32.BringWindowToTop(hwnd)
        user32.SetForegroundWindow(hwnd)
        if attached:
            user32.AttachThreadInput(my_tid, cur_tid, False)
    except Exception:
        pass


def force_repaint_screen_rect(x: int, y: int, w: int, h: int) -> None:
    """强制让屏幕 (x, y, w, h) 区域下方的窗口立即重绘。
    用于销毁无边框置顶窗口后清除残影：如果下面窗口静止（比如资源管理器），
    DWM 有时不会主动重绘该区域，看起来像是窗口内容还留在屏幕上，点一下才消失。"""
    if w <= 0 or h <= 0:
        return
    try:
        r = wt.RECT(int(x), int(y), int(x + w), int(y + h))
        pt = wt.POINT(int(x + w // 2), int(y + h // 2))
        hwnd = user32.WindowFromPoint(pt)
        if hwnd:
            root_hwnd = user32.GetAncestor(hwnd, 2) or hwnd  # GA_ROOT
            user32.RedrawWindow(root_hwnd, ctypes.byref(r), None, RDW_FLAGS_REDRAW)
        # 桌面也标脏（例如下面没有普通窗口、直接露出壁纸时）
        user32.RedrawWindow(None, ctypes.byref(r), None,
                            RDW_INVALIDATE | RDW_ERASE | RDW_ALLCHILDREN | RDW_UPDATENOW | RDW_ERASENOW)
        if dwmapi is not None:
            dwmapi.DwmFlush()
    except Exception:
        pass



# ==========================================================================
# DPI 适配
# ==========================================================================
def enable_dpi_awareness() -> None:
    """开启进程 DPI 感知，让 GDI 抓屏与 Tk 坐标都使用物理像素。"""
    try:
        # PER_MONITOR_AWARE_V2 = -4（Win10 1703+）
        ctx = ctypes.c_void_p((1 << (8 * ctypes.sizeof(c_void))) - 4)
        fn = user32.SetProcessDpiAwarenessContext
        fn.argtypes = [c_void]
        fn.restype = wt.BOOL
        if fn(ctx):
            return
    except Exception:
        pass
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)  # PROCESS_PER_MONITOR_DPI_AWARE
        return
    except Exception:
        pass
    try:
        user32.SetProcessDPIAware()
    except Exception:
        pass


def get_dpi() -> int:
    try:
        return int(user32.GetDpiForSystem()) or 96
    except Exception:
        hdc = user32.GetDC(None)
        dpi = gdi32.GetDeviceCaps(hdc, 88)  # LOGPIXELSX
        user32.ReleaseDC(None, hdc)
        return int(dpi) or 96


# ==========================================================================
# 屏幕抓取（GDI BitBlt -> RGB 字节串）
# ==========================================================================
class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [
        ("biSize", wt.DWORD),
        ("biWidth", wt.LONG),
        ("biHeight", wt.LONG),
        ("biPlanes", wt.WORD),
        ("biBitCount", wt.WORD),
        ("biCompression", wt.DWORD),
        ("biSizeImage", wt.DWORD),
        ("biXPelsPerMeter", wt.LONG),
        ("biYPelsPerMeter", wt.LONG),
        ("biClrUsed", wt.DWORD),
        ("biClrImportant", wt.DWORD),
    ]


class BITMAPINFO(ctypes.Structure):
    _fields_ = [("bmiHeader", BITMAPINFOHEADER), ("bmiColors", wt.DWORD * 3)]


def virtual_screen():
    """返回虚拟桌面（所有显示器合并）的左上角与宽高，单位为物理像素。"""
    x = user32.GetSystemMetrics(76)  # SM_XVIRTUALSCREEN
    y = user32.GetSystemMetrics(77)  # SM_YVIRTUALSCREEN
    w = user32.GetSystemMetrics(78)  # SM_CXVIRTUALSCREEN
    h = user32.GetSystemMetrics(79)  # SM_CYVIRTUALSCREEN
    if w <= 0 or h <= 0:
        x, y = 0, 0
        w, h = user32.GetSystemMetrics(0), user32.GetSystemMetrics(1)
    return x, y, w, h


def grab_rgb(x: int, y: int, w: int, h: int) -> bytes:
    """用 GDI BitBlt 抓取屏幕矩形，返回自上而下的 RGB 字节串（长度 w*h*3）。"""
    hdc_screen = user32.GetDC(None)
    hdc_mem = gdi32.CreateCompatibleDC(hdc_screen)
    if not hdc_screen or not hdc_mem:
        raise OSError("无法创建 GDI 设备上下文")
    hbmp = None
    old = None
    try:
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth = w
        bi.bmiHeader.biHeight = -h  # 负高度 = 自上而下存储
        bi.bmiHeader.biPlanes = 1
        bi.bmiHeader.biBitCount = 32
        bi.bmiHeader.biCompression = 0  # BI_RGB
        bits = c_void()
        hbmp = gdi32.CreateDIBSection(hdc_mem, ctypes.byref(bi), 0, ctypes.byref(bits), None, 0)
        if not hbmp:
            raise OSError("CreateDIBSection 失败")
        old = gdi32.SelectObject(hdc_mem, hbmp)
        ok = gdi32.BitBlt(hdc_mem, 0, 0, w, h, hdc_screen, x, y, SRCCOPY | CAPTUREBLT)
        if not ok:
            raise OSError("BitBlt 失败")
        buf = ctypes.string_at(bits, w * h * 4)
    finally:
        if old:
            gdi32.SelectObject(hdc_mem, old)
        if hbmp:
            gdi32.DeleteObject(hbmp)
        gdi32.DeleteDC(hdc_mem)
        user32.ReleaseDC(None, hdc_screen)
    # DIB 内存布局是 BGRA，这里拆通道后重排为 RGB
    rgb = bytearray(w * h * 3)
    rgb[0::3] = buf[2::4]
    rgb[1::3] = buf[1::4]
    rgb[2::3] = buf[0::4]
    return bytes(rgb)


# ==========================================================================
# 录屏：GDI 抓屏 + Media Foundation H.264/MP4 编码（纯标准库 ctypes）
# ==========================================================================
ole32 = ctypes.WinDLL("ole32")
mfplat = ctypes.WinDLL("mfplat")
mfreadwrite = ctypes.WinDLL("mfreadwrite")

MF_VERSION = 0x00020070
MFSTARTUP_FULL = 0
MFVideoFormat_H264 = GUID("34363248-0000-0010-8000-00AA00389B71")
MFVideoFormat_RGB32 = GUID("00000016-0000-0010-8000-00AA00389B71")
MFMediaType_Video = GUID("73646976-0000-0010-8000-00AA00389B71")
MF_MT_MAJOR_TYPE = GUID("48eba18e-f8c9-4687-bf11-0a74c9f96a8f")
MF_MT_SUBTYPE = GUID("f7e34c9a-42e8-4714-b74b-cb29d72c35e5")
MF_MT_AVG_BITRATE = GUID("20332624-fb0d-4d9e-bd0d-cbf6786c102e")
MF_MT_INTERLACE_MODE = GUID("e2724bb8-e676-4806-b4b2-a8d6efb44ccd")
MF_MT_FRAME_SIZE = GUID("1652c33d-d6b2-4012-b834-72030849a37d")
MF_MT_FRAME_RATE = GUID("c459a2e8-3d2c-4e44-b132-fee5156c7bb0")
MF_MT_PIXEL_ASPECT_RATIO = GUID("c6376a1e-8d0a-4027-be45-6d9a0ad39bb6")
MF_MT_DEFAULT_STRIDE = GUID("644b4e48-1e02-4516-b0eb-c01ca9d49ac6")
MF_MT_MPEG2_PROFILE = GUID("ad76a80b-2d5c-4d0b-b375-64e520137036")

# ---- 音频 / 摄像头相关 GUID 与常量 ----
MFMediaType_Audio = GUID("73647561-0000-0010-8000-00AA00389B71")
MFAudioFormat_PCM = GUID("00000001-0000-0010-8000-00AA00389B71")
MFAudioFormat_AAC = GUID("00001610-0000-0010-8000-00AA00389B71")
MF_MT_AUDIO_BITS_PER_SAMPLE = GUID("f2deb57f-40fa-4764-aa33-ed4f2d1ff669")
MF_MT_AUDIO_SAMPLES_PER_SECOND = GUID("5faeeae7-0290-4c31-9e8a-c534f68d9dba")
MF_MT_AUDIO_NUM_CHANNELS = GUID("37e48bf5-645e-4c5b-89de-ada9e29b696a")
MF_MT_AUDIO_AVG_BYTES_PER_SECOND = GUID("1aab75c8-cfef-451c-ab95-ac034b8e1731")
MF_MT_AUDIO_BLOCK_ALIGNMENT = GUID("322de230-9eeb-43bd-ab7a-ff412251541d")
CLSID_MMDeviceEnumerator = GUID("BCDE0395-E52F-467C-8E3D-C4579291692E")
IID_IMMDeviceEnumerator = GUID("A95664D2-9614-4F35-A746-DE8DB63617E6")
IID_IAudioClient = GUID("1CB9AD4C-DBFA-4c32-B178-C2F568A703B2")
IID_IAudioCaptureClient = GUID("C8ADBD64-E71E-48a0-A4DE-185C395CD317")
AUDCLNT_SHAREMODE_SHARED = 0
AUDCLNT_STREAMFLAGS_LOOPBACK = 0x00020000
AUDCLNT_BUFFERFLAGS_SILENT = 0x2
CLSCTX_ALL = 23
AUDIO_TARGET_SR = 48000
MF_DEVSOURCE_ATTRIBUTE_SOURCE_TYPE = GUID("c60ac5fe-252a-478f-a0ef-bc8fa5f7cad3")
MF_DEVSOURCE_ATTRIBUTE_SOURCE_TYPE_VIDCAP_GUID = GUID("8ac3587a-4ae7-42d8-99e0-0a6013eef90f")
IID_IMFMediaSource = GUID("279a808d-aec7-40c8-9c6b-a6b492c78a66")
MF_SOURCE_READER_FIRST_VIDEO_STREAM = 0xFFFFFFFC
HRESULT = ctypes.c_long

mf = ctypes.WinDLL("mf")
ole32.CoCreateInstance.argtypes = [
    ctypes.POINTER(GUID), ctypes.c_void_p, wt.DWORD,
    ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_void_p),
]
ole32.CoCreateInstance.restype = HRESULT
ole32.CoTaskMemFree.argtypes = [ctypes.c_void_p]
mfplat.MFCreateAttributes.argtypes = [ctypes.POINTER(ctypes.c_void_p), wt.UINT]
mfplat.MFCreateAttributes.restype = HRESULT
mf.MFEnumDeviceSources.argtypes = [
    ctypes.c_void_p, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p)), ctypes.POINTER(wt.UINT),
]
mf.MFEnumDeviceSources.restype = HRESULT
mfreadwrite.MFCreateSourceReaderFromMediaSource.argtypes = [
    ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p),
]
mfreadwrite.MFCreateSourceReaderFromMediaSource.restype = HRESULT


class WAVEFORMATEX(ctypes.Structure):
    _fields_ = [
        ("wFormatTag", wt.WORD), ("nChannels", wt.WORD), ("nSamplesPerSec", wt.DWORD),
        ("nAvgBytesPerSec", wt.DWORD), ("nBlockAlign", wt.WORD), ("wBitsPerSample", wt.WORD),
        ("cbSize", wt.WORD),
    ]

ole32.CoInitializeEx.argtypes = [ctypes.c_void_p, wt.DWORD]
ole32.CoInitializeEx.restype = ctypes.c_long
ole32.CoUninitialize.argtypes = []
mfplat.MFStartup.argtypes = [wt.ULONG, wt.DWORD]
mfplat.MFStartup.restype = ctypes.c_long
mfplat.MFShutdown.argtypes = []
mfplat.MFShutdown.restype = ctypes.c_long
mfplat.MFCreateMediaType.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
mfplat.MFCreateMediaType.restype = ctypes.c_long
mfplat.MFCreateSample.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
mfplat.MFCreateSample.restype = ctypes.c_long
mfplat.MFCreateMemoryBuffer.argtypes = [wt.DWORD, ctypes.POINTER(ctypes.c_void_p)]
mfplat.MFCreateMemoryBuffer.restype = ctypes.c_long
mfreadwrite.MFCreateSinkWriterFromURL.argtypes = [
    wt.LPCWSTR, ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p),
]
mfreadwrite.MFCreateSinkWriterFromURL.restype = ctypes.c_long


def _hr_check(hr, what: str):
    if hr < 0:
        raise OSError(f"{what} failed: 0x{hr & 0xFFFFFFFF:08X}")
    return hr


_VFUNC_CACHE: dict = {}

def _com_vcall(obj, index: int, restype, argtypes, *args):
    # 缓存 ctypes 函数原型：每帧多次 COM 调用时不再重复创建 WINFUNCTYPE 类
    key = (restype, tuple(argtypes) if argtypes else ())
    fn_type = _VFUNC_CACHE.get(key)
    if fn_type is None:
        fn_type = ctypes.WINFUNCTYPE(restype, ctypes.c_void_p, *key[1])
        _VFUNC_CACHE[key] = fn_type
    vtbl = ctypes.cast(obj, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p))).contents
    fn = fn_type(vtbl[index])
    return fn(obj, *args)


def _com_release(obj):
    if obj:
        try:
            _com_vcall(obj, 2, wt.ULONG, [])
        except Exception:
            pass


def _attr_set_u32(obj, guid, val):
    _hr_check(_com_vcall(obj, 21, ctypes.c_long, [ctypes.POINTER(GUID), wt.UINT],
                         ctypes.byref(guid), val), "SetUINT32")


def _attr_set_u64(obj, guid, val):
    _hr_check(_com_vcall(obj, 22, ctypes.c_long, [ctypes.POINTER(GUID), ctypes.c_uint64],
                         ctypes.byref(guid), val), "SetUINT64")


def _attr_set_guid(obj, guid, val):
    _hr_check(_com_vcall(obj, 24, ctypes.c_long, [ctypes.POINTER(GUID), ctypes.POINTER(GUID)],
                         ctypes.byref(guid), ctypes.byref(val)), "SetGUID")


def _attr_get_u32(obj, guid) -> int:
    val = wt.UINT()
    _hr_check(_com_vcall(obj, 7, ctypes.c_long, [ctypes.POINTER(GUID), ctypes.POINTER(wt.UINT)],
                         ctypes.byref(guid), ctypes.byref(val)), "GetUINT32")
    return int(val.value)


def _attr_get_u64(obj, guid) -> int:
    val = ctypes.c_uint64()
    _hr_check(_com_vcall(obj, 8, ctypes.c_long, [ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_uint64)],
                         ctypes.byref(guid), ctypes.byref(val)), "GetUINT64")
    return int(val.value)


def _clamp_s16(v: float) -> int:
    iv = int(round(v))
    if iv > 32767:
        return 32767
    if iv < -32768:
        return -32768
    return iv


class _PcmConverter:
    """把 WASAPI 混音格式（float32 / PCM16 / PCM32 / PCM24，任意声道与采样率）转换为
    48 kHz、双声道、16 bit PCM，带流式线性重采样（跨包保留连续相位）。"""

    def __init__(self, channels: int, rate: int, bits: int, is_float: bool, block_align: int):
        self.channels = max(1, int(channels))
        self.rate = max(8000, int(rate))
        self.bits = int(bits)
        self.is_float = bool(is_float)
        self.block_align = max(1, int(block_align))
        self.step = self.rate / float(AUDIO_TARGET_SR)
        self._prev: tuple[int, int] | None = None
        self._total_in = 0
        self._out_index = 0

    def reset(self):
        self._prev = None
        self._total_in = 0
        self._out_index = 0

    def _to_stereo_s16(self, raw: bytes, frames: int) -> array.array:
        out = array.array("h")
        ch = self.channels
        if frames <= 0:
            return out
        if self.is_float and self.bits == 32:
            vals = array.array("f")
            vals.frombytes(raw[:frames * ch * 4])
            if ch == 1:
                for v in vals:
                    s = _clamp_s16(v * 32767.0)
                    out.append(s)
                    out.append(s)
            elif ch == 2:
                n = min(len(vals), frames * 2)
                for i in range(0, n - 1, 2):
                    out.append(_clamp_s16(vals[i] * 32767.0))
                    out.append(_clamp_s16(vals[i + 1] * 32767.0))
            else:
                for f in range(frames):
                    base = f * ch
                    if base + 1 < len(vals):
                        out.append(_clamp_s16(vals[base] * 32767.0))
                        out.append(_clamp_s16(vals[base + 1] * 32767.0))
        elif self.bits == 16:
            vals = array.array("h")
            vals.frombytes(raw[:frames * ch * 2])
            if ch == 1:
                for v in vals:
                    out.append(v)
                    out.append(v)
            elif ch == 2:
                out.extend(vals[:frames * 2])
            else:
                for f in range(frames):
                    base = f * ch
                    out.append(vals[base] if base < len(vals) else 0)
                    out.append(vals[base + 1] if base + 1 < len(vals) else 0)
        elif self.bits == 32:
            vals = array.array("i")
            vals.frombytes(raw[:frames * ch * 4])
            if ch == 1:
                for v in vals:
                    s = _clamp_s16(v / 65536.0)
                    out.append(s)
                    out.append(s)
            else:
                for f in range(frames):
                    base = f * ch
                    for c in range(min(2, ch)):
                        idx = base + c
                        out.append(_clamp_s16(vals[idx] / 65536.0) if idx < len(vals) else 0)
                    if ch == 1:
                        pass
        elif self.bits == 24:
            stride = ch * 3
            for f in range(frames):
                base = f * stride
                pair = []
                for c in range(min(2, ch)):
                    off = base + c * 3
                    if off + 2 < len(raw):
                        b0, b1, b2 = raw[off], raw[off + 1], raw[off + 2]
                        v = b0 | (b1 << 8) | (b2 << 16)
                        if v & 0x800000:
                            v -= 0x1000000
                        pair.append(_clamp_s16(v / 256.0))
                    else:
                        pair.append(0)
                if ch == 1:
                    out.append(pair[0]); out.append(pair[0])
                else:
                    out.append(pair[0]); out.append(pair[1])
        else:
            # 未知格式：输出静音，避免异常中断录屏
            out.extend([0] * (frames * 2))
        if ch >= 2 and len(out) > frames * 2:
            del out[frames * 2:]
        elif len(out) < frames * 2:
            out.extend([0] * (frames * 2 - len(out)))
        return out

    def feed(self, raw: bytes, frames: int) -> bytes:
        if frames <= 0:
            return b""
        st = self._to_stereo_s16(raw, frames)
        if self.step == 1.0 and self._prev is None:
            # 常见 48k 路径：直接输出
            self._total_in += frames
            self._out_index += frames
            self._prev = (st[-2], st[-1]) if len(st) >= 2 else None
            return st.tobytes()
        start = self._total_in
        if self._prev is None:
            combined = st
            base = start
        else:
            combined = array.array("h", [self._prev[0], self._prev[1]])
            combined.extend(st)
            base = start - 1
        n = len(combined) // 2
        out = array.array("h")
        step = self.step
        while True:
            t = self._out_index * step
            rel = t - base
            if rel > n - 1 + 1e-9:
                break
            if rel < 0:
                self._out_index += 1
                continue
            i = int(rel)
            frac = rel - i
            if i >= n:
                i = n - 1
                frac = 0.0
            if frac > 1e-6 and i + 1 < n:
                l0, r0 = combined[2 * i], combined[2 * i + 1]
                l1, r1 = combined[2 * (i + 1)], combined[2 * (i + 1) + 1]
                l = _clamp_s16(l0 + (l1 - l0) * frac)
                r = _clamp_s16(r0 + (r1 - r0) * frac)
            else:
                l, r = combined[2 * i], combined[2 * i + 1]
            out.append(l)
            out.append(r)
            self._out_index += 1
        self._prev = (st[-2], st[-1]) if len(st) >= 2 else self._prev
        self._total_in = start + frames
        return out.tobytes()


class _WasapiCapture:
    """WASAPI 共享模式采集：loopback=True 采集系统声音（默认播放设备），False 采集麦克风。"""

    def __init__(self, loopback: bool):
        self.loopback = loopback
        self.enumerator = None
        self.device = None
        self.client = None
        self.capture = None
        self._fmt_ptr = None
        self.conv: _PcmConverter | None = None
        self.ok = False
        self.desc = "系统声音" if loopback else "麦克风"
        # 共享模式采集在静音/无音频流时可能收不到包，按墙钟时间补静音以保持音画同步
        self._last_wall: float | None = None
        self._carry = 0.0

    def open(self):
        en = ctypes.c_void_p()
        dev = ctypes.c_void_p()
        ac = ctypes.c_void_p()
        cc = ctypes.c_void_p()
        fmt_ptr = ctypes.c_void_p()
        self._fmt_ptr = fmt_ptr
        try:
            hr = ole32.CoCreateInstance(
                ctypes.byref(CLSID_MMDeviceEnumerator), None, CLSCTX_ALL,
                ctypes.byref(IID_IMMDeviceEnumerator), ctypes.byref(en))
            _hr_check(hr, f"{self.desc}: CoCreateInstance(MMDeviceEnumerator)")
            self.enumerator = en
            hr = _com_vcall(
                en, 4, HRESULT, [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_void_p)],
                0 if self.loopback else 1, 0, ctypes.byref(dev))
            if hr < 0:
                raise OSError(f"GetDefaultAudioEndpoint 0x{hr & 0xFFFFFFFF:08X}")
            self.device = dev
            hr = _com_vcall(
                dev, 3, HRESULT,
                [ctypes.POINTER(GUID), wt.DWORD, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)],
                ctypes.byref(IID_IAudioClient), CLSCTX_ALL, None, ctypes.byref(ac))
            _hr_check(hr, f"{self.desc}: Activate(AudioClient)")
            self.client = ac
            hr = _com_vcall(ac, 8, HRESULT, [ctypes.POINTER(ctypes.c_void_p)], ctypes.byref(fmt_ptr))
            _hr_check(hr, f"{self.desc}: GetMixFormat")
            wfx = ctypes.cast(fmt_ptr, ctypes.POINTER(WAVEFORMATEX)).contents
            tag = int(wfx.wFormatTag)
            is_float = tag == 3
            bits = int(wfx.wBitsPerSample)
            if tag == 0xFFFE and wfx.cbSize >= 22:
                raw40 = ctypes.string_at(fmt_ptr, 40)
                sub = GUID()
                ctypes.memmove(ctypes.byref(sub), raw40[24:40], 16)
                if sub.Data1 == 3:
                    is_float = True
                elif sub.Data1 == 1:
                    is_float = False
            self.conv = _PcmConverter(wfx.nChannels, wfx.nSamplesPerSec, bits, is_float, wfx.nBlockAlign)
            flags = AUDCLNT_STREAMFLAGS_LOOPBACK if self.loopback else 0
            hr = _com_vcall(
                ac, 3, HRESULT,
                [ctypes.c_int, wt.DWORD, ctypes.c_int64, ctypes.c_int64, ctypes.c_void_p, ctypes.c_void_p],
                AUDCLNT_SHAREMODE_SHARED, flags, 10_000_000, 0, fmt_ptr, None)
            if hr < 0:
                raise OSError(f"IAudioClient.Initialize 0x{hr & 0xFFFFFFFF:08X}")
            hr = _com_vcall(
                ac, 14, HRESULT,
                [ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_void_p)],
                ctypes.byref(IID_IAudioCaptureClient), ctypes.byref(cc))
            _hr_check(hr, f"{self.desc}: GetService(CaptureClient)")
            self.capture = cc
            hr = _com_vcall(ac, 10, HRESULT, [])
            _hr_check(hr, f"{self.desc}: Start")
            self._last_wall = time.perf_counter()
            self._carry = 0.0
            self.ok = True
            return self
        except Exception:
            self.close()
            raise

    def read_pcm(self) -> bytes:
        if not self.ok or not self.capture or not self.conv:
            return b""
        out = bytearray()
        for _ in range(64):
            pkt = wt.UINT()
            hr = _com_vcall(self.capture, 5, HRESULT, [ctypes.POINTER(wt.UINT)], ctypes.byref(pkt))
            if hr < 0 or pkt.value == 0:
                break
            guard = 0
            while pkt.value > 0 and guard < 256:
                guard += 1
                data = ctypes.c_void_p()
                frames = wt.UINT()
                flags = wt.DWORD()
                devpos = ctypes.c_uint64()
                qpc = ctypes.c_uint64()
                hr = _com_vcall(
                    self.capture, 3, HRESULT,
                    [ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(wt.UINT),
                     ctypes.POINTER(wt.DWORD), ctypes.POINTER(ctypes.c_uint64),
                     ctypes.POINTER(ctypes.c_uint64)],
                    ctypes.byref(data), ctypes.byref(frames), ctypes.byref(flags),
                    ctypes.byref(devpos), ctypes.byref(qpc))
                if hr < 0:
                    break
                n = int(frames.value)
                if n > 0:
                    ba = max(1, self.conv.block_align)
                    if flags.value & AUDCLNT_BUFFERFLAGS_SILENT or not data.value:
                        raw = bytes(n * ba)
                    else:
                        raw = ctypes.string_at(data.value, n * ba)
                    out.extend(self.conv.feed(raw, n))
                _com_vcall(self.capture, 4, HRESULT, [wt.UINT], n)
                hr = _com_vcall(self.capture, 5, HRESULT, [ctypes.POINTER(wt.UINT)], ctypes.byref(pkt))
                if hr < 0:
                    break
        now = time.perf_counter()
        last = self._last_wall
        self._last_wall = now
        dt = 0.0 if last is None else max(0.0, min(0.25, now - last))
        got_frames = len(out) // 4
        self._carry += dt * AUDIO_TARGET_SR - got_frames
        if self._carry < -AUDIO_TARGET_SR * 0.25:
            self._carry = -AUDIO_TARGET_SR * 0.25
        pad_frames = int(self._carry)
        if pad_frames >= 120:
            self._carry -= pad_frames
            pcm_out = bytes(pad_frames * 4) + bytes(out)
        else:
            pcm_out = bytes(out)
        return pcm_out

    def close(self):
        self.ok = False
        for obj, idx in ((self.capture, None), (self.client, None), (self.device, None), (self.enumerator, None)):
            if obj:
                try:
                    if obj is self.client:
                        _com_vcall(obj, 11, HRESULT, [])  # IAudioClient.Stop
                except Exception:
                    pass
                _com_release(obj)
        self.capture = self.client = self.device = self.enumerator = None
        if self._fmt_ptr is not None and self._fmt_ptr.value:
            try:
                ole32.CoTaskMemFree(self._fmt_ptr)
            except Exception:
                pass
        self._fmt_ptr = None


import warnings
with warnings.catch_warnings():
    warnings.simplefilter("ignore", DeprecationWarning)
    try:
        import audioop as _audioop
    except Exception:
        _audioop = None


def _mix_pcm(a: bytes, b: bytes) -> bytes:
    if not a:
        return b
    if not b:
        return a
    n = max(len(a), len(b)) // 4 * 4
    if _audioop is not None:
        # 常见等长 20 ms 块直接用 C 实现饱和加法，避免逐样本 Python 循环
        aa = a[:len(a) // 4 * 4]
        bb = b[:len(b) // 4 * 4]
        if len(aa) != n:
            aa = aa + bytes(n - len(aa))
        if len(bb) != n:
            bb = bb + bytes(n - len(bb))
        return _audioop.add(aa, bb, 2)
    aa = array.array("h")
    aa.frombytes(a[:len(a) // 4 * 4])
    bb = array.array("h")
    bb.frombytes(b[:len(b) // 4 * 4])
    if len(aa) < n // 2:
        aa.extend([0] * (n // 2 - len(aa)))
    if len(bb) < n // 2:
        bb.extend([0] * (n // 2 - len(bb)))
    out = array.array("h", [0]) * (n // 2)
    for i in range(n // 2):
        v = aa[i] + bb[i]
        out[i] = 32767 if v > 32767 else (-32768 if v < -32768 else v)
    return out.tobytes()


class GdiGrabber:
    """复用 GDI 设备上下文与 32 位 DIB Section，按帧抓取 top-down BGRA 字节串。"""

    def __init__(self, x: int, y: int, w: int, h: int):
        self.x, self.y, self.w, self.h = x, y, w, h
        self.hdc_screen = None
        self.hdc_mem = None
        self.hbmp = None
        self.old = None
        self.bits = c_void()
        self.size = w * h * 4
        try:
            self.hdc_screen = user32.GetDC(None)
            if not self.hdc_screen:
                raise OSError("无法获取屏幕 DC")
            self.hdc_mem = gdi32.CreateCompatibleDC(self.hdc_screen)
            if not self.hdc_mem:
                raise OSError("无法创建内存 DC")
            bi = BITMAPINFO()
            bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
            bi.bmiHeader.biWidth = w
            bi.bmiHeader.biHeight = -h  # 负高度 = top-down
            bi.bmiHeader.biPlanes = 1
            bi.bmiHeader.biBitCount = 32
            bi.bmiHeader.biCompression = 0
            self.hbmp = gdi32.CreateDIBSection(
                self.hdc_mem, ctypes.byref(bi), 0, ctypes.byref(self.bits), None, 0)
            if not self.hbmp:
                raise OSError("CreateDIBSection 失败")
            self.old = gdi32.SelectObject(self.hdc_mem, self.hbmp)
        except Exception:
            self.close()
            raise

    def capture(self):
        """只抓屏到复用的 32 位 DIB，不复制成 Python bytes；调用后用 self.bits / self.size 读取。"""
        ok = gdi32.BitBlt(
            self.hdc_mem, 0, 0, self.w, self.h,
            self.hdc_screen, self.x, self.y, SRCCOPY | CAPTUREBLT)
        if not ok:
            raise OSError("BitBlt 失败")
        return self.bits, self.size

    def grab(self) -> bytes:
        self.capture()
        return ctypes.string_at(self.bits, self.size)

    def close(self):
        try:
            if self.old and self.hdc_mem:
                gdi32.SelectObject(self.hdc_mem, self.old)
        except Exception:
            pass
        self.old = None
        try:
            if self.hbmp:
                gdi32.DeleteObject(self.hbmp)
        except Exception:
            pass
        self.hbmp = None
        try:
            if self.hdc_mem:
                gdi32.DeleteDC(self.hdc_mem)
        except Exception:
            pass
        self.hdc_mem = None
        try:
            if self.hdc_screen:
                user32.ReleaseDC(None, self.hdc_screen)
        except Exception:
            pass
        self.hdc_screen = None


class _BgraScaler:
    """用 GDI StretchBlt 在内存 DIB 间缩放摄像头 BGRA 帧（保持 32 位 top-down 字节序）。"""

    def __init__(self):
        self.hdc_screen = None
        self.hdc_src = None
        self.hdc_dst = None
        self.hbmp_src = None
        self.hbmp_dst = None
        self.old_src = None
        self.old_dst = None
        self.bits_src = c_void()
        self.bits_dst = c_void()
        self.native = (0, 0, 0, 0)

    def _ensure(self, sw: int, sh: int, dw: int, dh: int):
        if self.native == (sw, sh, dw, dh) and self.hdc_dst:
            return
        self.close()
        self.hdc_screen = user32.GetDC(None)
        if not self.hdc_screen:
            raise OSError("无法获取屏幕 DC")
        self.hdc_src = gdi32.CreateCompatibleDC(self.hdc_screen)
        self.hdc_dst = gdi32.CreateCompatibleDC(self.hdc_screen)
        if not self.hdc_src or not self.hdc_dst:
            raise OSError("无法创建缩放用内存 DC")

        def make_dib(dc, w, h, bits_ref):
            bi = BITMAPINFO()
            bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
            bi.bmiHeader.biWidth = w
            bi.bmiHeader.biHeight = -h
            bi.bmiHeader.biPlanes = 1
            bi.bmiHeader.biBitCount = 32
            bi.bmiHeader.biCompression = 0
            hb = gdi32.CreateDIBSection(dc, ctypes.byref(bi), 0, ctypes.byref(bits_ref), None, 0)
            if not hb:
                raise OSError("CreateDIBSection 失败")
            return hb

        self.hbmp_src = make_dib(self.hdc_src, sw, sh, self.bits_src)
        self.old_src = gdi32.SelectObject(self.hdc_src, self.hbmp_src)
        self.hbmp_dst = make_dib(self.hdc_dst, dw, dh, self.bits_dst)
        self.old_dst = gdi32.SelectObject(self.hdc_dst, self.hbmp_dst)
        gdi32.SetStretchBltMode(self.hdc_dst, COLORONCOLOR_MODE)
        gdi32.SetBrushOrgEx(self.hdc_dst, 0, 0, None)
        self.native = (sw, sh, dw, dh)

    def scale(self, src: bytes, sw: int, sh: int, dw: int, dh: int) -> bytes:
        self._ensure(sw, sh, dw, dh)
        need = sw * sh * 4
        ctypes.memmove(self.bits_src, src[:need], need)
        ok = gdi32.StretchBlt(
            self.hdc_dst, 0, 0, dw, dh, self.hdc_src, 0, 0, sw, sh, SRCCOPY)
        if not ok:
            raise OSError("StretchBlt 失败")
        return ctypes.string_at(self.bits_dst, dw * dh * 4)

    def close(self):
        for dc, old, bmp in ((self.hdc_src, self.old_src, self.hbmp_src),
                             (self.hdc_dst, self.old_dst, self.hbmp_dst)):
            try:
                if old and dc:
                    gdi32.SelectObject(dc, old)
            except Exception:
                pass
            try:
                if bmp:
                    gdi32.DeleteObject(bmp)
            except Exception:
                pass
            try:
                if dc:
                    gdi32.DeleteDC(dc)
            except Exception:
                pass
        try:
            if self.hdc_screen:
                user32.ReleaseDC(None, self.hdc_screen)
        except Exception:
            pass
        self.hdc_screen = self.hdc_src = self.hdc_dst = None
        self.hbmp_src = self.hbmp_dst = None
        self.old_src = self.old_dst = None
        self.bits_src = c_void()
        self.bits_dst = c_void()
        self.native = (0, 0, 0, 0)


class CameraCapture(threading.Thread):
    """后台摄像头采集线程（Media Foundation Source Reader -> RGB32 帧）。无摄像头时自动退出。"""

    def __init__(self):
        super().__init__(daemon=True, name="camera-capture")
        self._stop_evt = threading.Event()
        self._lock = threading.Lock()
        self._latest: tuple[bytes, int, int, float] | None = None
        self.ok = False
        self.available = False
        self.error: str | None = None
        self.frame_count = 0

    def get_frame(self):
        with self._lock:
            return self._latest

    def stop(self):
        self._stop_evt.set()

    def _read_loop(self, reader, w: int, h: int, stride: int) -> None:
        stream_idx = wt.DWORD()
        stream_flags = wt.DWORD()
        ts = ctypes.c_int64()
        size = w * h * 4
        while not self._stop_evt.is_set():
            sample = ctypes.c_void_p()
            hr = _com_vcall(
                reader, 9, HRESULT,
                [wt.DWORD, wt.DWORD, ctypes.POINTER(wt.DWORD), ctypes.POINTER(wt.DWORD),
                 ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_void_p)],
                MF_SOURCE_READER_FIRST_VIDEO_STREAM, 0, ctypes.byref(stream_idx),
                ctypes.byref(stream_flags), ctypes.byref(ts), ctypes.byref(sample))
            if hr < 0:
                if not self._stop_evt.is_set():
                    logging.warning("摄像头 ReadSample 失败 0x%08X", hr & 0xFFFFFFFF)
                break
            if not sample.value:
                if stream_flags.value & 0x2:  # EOS
                    break
                continue
            try:
                buf = ctypes.c_void_p()
                hr = _com_vcall(sample, 41, HRESULT, [ctypes.POINTER(ctypes.c_void_p)], ctypes.byref(buf))
                if hr < 0 or not buf.value:
                    continue
                try:
                    ptr = ctypes.c_void_p()
                    max_len = wt.DWORD()
                    cur_len = wt.DWORD()
                    hr = _com_vcall(
                        buf, 3, HRESULT,
                        [ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(wt.DWORD), ctypes.POINTER(wt.DWORD)],
                        ctypes.byref(ptr), ctypes.byref(max_len), ctypes.byref(cur_len))
                    if hr < 0:
                        continue
                    try:
                        raw = ctypes.string_at(ptr.value, min(cur_len.value, max_len.value))
                    finally:
                        _com_vcall(buf, 4, HRESULT, [])
                    row_bytes = w * 4
                    if abs(stride) >= row_bytes and len(raw) >= row_bytes * h:
                        if stride < 0:
                            fixed = bytearray(size)
                            for y in range(h):
                                src_off = (h - 1 - y) * abs(stride)
                                fixed[y * row_bytes:(y + 1) * row_bytes] = raw[src_off:src_off + row_bytes]
                            frame = bytes(fixed)
                        elif stride == row_bytes:
                            frame = raw[:size]
                        else:
                            fixed = bytearray(size)
                            for y in range(h):
                                src_off = y * stride
                                fixed[y * row_bytes:(y + 1) * row_bytes] = raw[src_off:src_off + row_bytes]
                            frame = bytes(fixed)
                        with self._lock:
                            self._latest = (frame, w, h, time.perf_counter())
                        self.frame_count += 1
                    else:
                        logging.warning("摄像头帧大小异常 raw=%d stride=%d %dx%d", len(raw), stride, w, h)
                finally:
                    _com_release(buf)
            finally:
                _com_release(sample)

    def run(self):
        ole_ok = False
        mf_ok = False
        attrs = ctypes.c_void_p()
        arr = None
        act = None
        source = None
        reader = None
        try:
            _hr_check(ole32.CoInitializeEx(None, 2), "摄像头 CoInitializeEx")
            ole_ok = True
            _hr_check(mfplat.MFStartup(MF_VERSION, MFSTARTUP_FULL), "摄像头 MFStartup")
            mf_ok = True
            hr = mfplat.MFCreateAttributes(ctypes.byref(attrs), 1)
            _hr_check(hr, "MFCreateAttributes")
            _attr_set_guid(attrs, MF_DEVSOURCE_ATTRIBUTE_SOURCE_TYPE,
                           MF_DEVSOURCE_ATTRIBUTE_SOURCE_TYPE_VIDCAP_GUID)
            arr_ptr = ctypes.POINTER(ctypes.c_void_p)()
            count = wt.UINT()
            hr = mf.MFEnumDeviceSources(attrs, ctypes.byref(arr_ptr), ctypes.byref(count))
            _hr_check(hr, "MFEnumDeviceSources")
            arr = arr_ptr
            if not arr_ptr or count.value <= 0:
                logging.info("未检测到摄像头，跳过画中画")
                self.error = "未检测到摄像头"
                return
            act_val = arr_ptr[0]
            if not act_val:
                logging.info("未检测到摄像头，跳过画中画")
                self.error = "未检测到摄像头"
                return
            act = ctypes.c_void_p(act_val)
            source = ctypes.c_void_p()
            hr = _com_vcall(act, 33, HRESULT, [ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_void_p)],
                            ctypes.byref(IID_IMFMediaSource), ctypes.byref(source))
            _hr_check(hr, "IMFActivate.ActivateObject")
            reader = ctypes.c_void_p()
            hr = mfreadwrite.MFCreateSourceReaderFromMediaSource(source, None, ctypes.byref(reader))
            _hr_check(hr, "MFCreateSourceReaderFromMediaSource")
            target = ctypes.c_void_p()
            _hr_check(mfplat.MFCreateMediaType(ctypes.byref(target)), "MFCreateMediaType camera")
            _attr_set_guid(target, MF_MT_MAJOR_TYPE, MFMediaType_Video)
            _attr_set_guid(target, MF_MT_SUBTYPE, MFVideoFormat_RGB32)
            _attr_set_u32(target, MF_MT_INTERLACE_MODE, 2)
            hr = _com_vcall(reader, 7, HRESULT, [wt.DWORD, ctypes.c_void_p, ctypes.c_void_p],
                            MF_SOURCE_READER_FIRST_VIDEO_STREAM, None, target)
            _com_release(target)
            if hr < 0:
                raise OSError(f"SetCurrentMediaType(RGB32) 0x{hr & 0xFFFFFFFF:08X}")
            cur = ctypes.c_void_p()
            hr = _com_vcall(reader, 6, HRESULT, [wt.DWORD, ctypes.POINTER(ctypes.c_void_p)],
                            MF_SOURCE_READER_FIRST_VIDEO_STREAM, ctypes.byref(cur))
            _hr_check(hr, "GetCurrentMediaType")
            try:
                fs = _attr_get_u64(cur, MF_MT_FRAME_SIZE)
                w, h = fs >> 32, fs & 0xFFFFFFFF
                try:
                    stride = _attr_get_u32(cur, MF_MT_DEFAULT_STRIDE)
                    if stride >= 0x80000000:
                        stride -= 0x100000000
                except Exception:
                    stride = w * 4
            finally:
                _com_release(cur)
            if w <= 0 or h <= 0:
                raise OSError(f"摄像头分辨率异常 {w}x{h}")
            self.ok = True
            self.available = True
            logging.info("摄像头画中画已启动：%dx%d stride=%s", w, h, stride)
            self._read_loop(reader, w, h, stride)
        except Exception as e:
            if not self._stop_evt.is_set():
                self.error = str(e) or type(e).__name__
                logging.warning("摄像头画中画不可用：%s", self.error)
        finally:
            self.ok = False
            if reader:
                _com_release(reader)
            if source:
                _com_release(source)
            if arr:
                try:
                    cnt = count.value if 'count' in locals() else 0
                    for i in range(cnt):
                        try:
                            v = arr[i]
                            if v:
                                _com_release(ctypes.c_void_p(v))
                        except Exception:
                            pass
                    ole32.CoTaskMemFree(ctypes.cast(arr, ctypes.c_void_p))
                except Exception:
                    pass
            if attrs:
                _com_release(attrs)
            if mf_ok:
                try:
                    mfplat.MFShutdown()
                except Exception:
                    pass
            if ole_ok:
                try:
                    ole32.CoUninitialize()
                except Exception:
                    pass


def _composite_pip(frame: bytearray, w: int, h: int, cam_frame: tuple[bytes, int, int, float],
                   scaler: _BgraScaler) -> bool:
    """把摄像头画面按比例缩放并带 2px 浅色边框合成到录屏帧右下角（BGRA）。"""
    if cam_frame is None:
        return False
    cam, cw, ch, _ts = cam_frame
    if cw <= 0 or ch <= 0 or not cam:
        return False
    max_w = min(300, max(96, int(w * 0.28)))
    max_h = min(224, max(72, int(h * 0.32)))
    margin = 12
    avail_w = max(32, w - margin * 2 - 4)
    avail_h = max(24, h - margin * 2 - 4)
    max_w = min(max_w, avail_w)
    max_h = min(max_h, avail_h)
    scale = min(max_w / cw, max_h / ch)
    dw = max(32, int(cw * scale))
    dh = max(24, int(ch * scale))
    if dw + margin * 2 + 4 > w or dh + margin * 2 + 4 > h:
        scale = min((w - margin * 2 - 4) / cw, (h - margin * 2 - 4) / ch)
        dw = max(16, int(cw * scale))
        dh = max(16, int(ch * scale))
    try:
        scaled = scaler.scale(cam, cw, ch, dw, dh)
    except Exception:
        logging.exception("摄像头画面缩放失败")
        return False
    x = max(margin, w - dw - margin)
    y = max(margin, h - dh - margin)
    border = 2
    # 边框（浅灰 BGR）
    bx0, by0 = max(0, x - border), max(0, y - border)
    bx1, by1 = min(w, x + dw + border), min(h, y + dh + border)
    row_line = bytes([235, 235, 235, 255]) * (bx1 - bx0)
    for yy in range(by0, min(h, y)):
        frame[(yy * w + bx0) * 4:(yy * w + bx1) * 4] = row_line
    for yy in range(min(h, y + dh), by1):
        frame[(yy * w + bx0) * 4:(yy * w + bx1) * 4] = row_line
    for yy in range(max(by0, y), min(h, y + dh)):
        frame[(yy * w + bx0) * 4:(yy * w + x) * 4] = bytes([235, 235, 235, 255]) * (x - bx0)
        line_x1 = min(w, x + dw + border)
        if line_x1 > x + dw:
            frame[(yy * w + x + dw) * 4:(yy * w + line_x1) * 4] = bytes([235, 235, 235, 255]) * (line_x1 - x - dw)
    row_len = dw * 4
    for yy in range(dh):
        dy = y + yy
        if dy >= h:
            break
        src_off = yy * row_len
        dst_off = (dy * w + x) * 4
        frame[dst_off:dst_off + row_len] = scaled[src_off:src_off + row_len]
    return True


class _MfRecorder:
    """IMF SinkWriter 封装：输入 RGB32（top-down BGRA），输出 H.264 MP4；可选 PCM->AAC 音轨。"""

    def __init__(self, path: Path, width: int, height: int, fps: int = 30, bitrate: int | None = None,
                 audio: bool = False):
        self.path = str(path)
        self.width = max(2, width - (width & 1))
        self.height = max(2, height - (height & 1))
        self.fps = fps
        self.bitrate = bitrate or max(800_000, min(12_000_000, self.width * self.height * 4))
        self.use_audio = bool(audio)
        self.writer = ctypes.c_void_p()
        self.stream = wt.DWORD()
        self.out_type = ctypes.c_void_p()
        self.in_type = ctypes.c_void_p()
        self.audio_stream = wt.DWORD()
        self.audio_out_type = None
        self.audio_in_type = None
        self.sample = None
        self.buffer = None
        self.started = False
        self.frames = 0
        self.last_time = -1
        self.audio_chunks = 0

    def open(self):
        out_type = ctypes.c_void_p()
        _hr_check(mfplat.MFCreateMediaType(ctypes.byref(out_type)), "MFCreateMediaType out")
        self.out_type = out_type
        _attr_set_guid(out_type, MF_MT_MAJOR_TYPE, MFMediaType_Video)
        _attr_set_guid(out_type, MF_MT_SUBTYPE, MFVideoFormat_H264)
        _attr_set_u32(out_type, MF_MT_AVG_BITRATE, self.bitrate)
        _attr_set_u32(out_type, MF_MT_MPEG2_PROFILE, 66)  # Baseline
        _attr_set_u32(out_type, MF_MT_INTERLACE_MODE, 2)  # Progressive
        _attr_set_u64(out_type, MF_MT_FRAME_SIZE, (self.width << 32) | self.height)
        _attr_set_u64(out_type, MF_MT_FRAME_RATE, (self.fps << 32) | 1)
        _attr_set_u64(out_type, MF_MT_PIXEL_ASPECT_RATIO, (1 << 32) | 1)
        _hr_check(mfreadwrite.MFCreateSinkWriterFromURL(
            self.path, None, None, ctypes.byref(self.writer)), "MFCreateSinkWriterFromURL")
        writer = self.writer
        _hr_check(_com_vcall(writer, 3, ctypes.c_long,
                             [ctypes.c_void_p, ctypes.POINTER(wt.DWORD)],
                             out_type, ctypes.byref(self.stream)), "AddStream")

        in_type = ctypes.c_void_p()
        _hr_check(mfplat.MFCreateMediaType(ctypes.byref(in_type)), "MFCreateMediaType in")
        self.in_type = in_type
        _attr_set_guid(in_type, MF_MT_MAJOR_TYPE, MFMediaType_Video)
        _attr_set_guid(in_type, MF_MT_SUBTYPE, MFVideoFormat_RGB32)
        _attr_set_u32(in_type, MF_MT_INTERLACE_MODE, 2)
        _attr_set_u64(in_type, MF_MT_FRAME_SIZE, (self.width << 32) | self.height)
        _attr_set_u64(in_type, MF_MT_FRAME_RATE, (self.fps << 32) | 1)
        _attr_set_u64(in_type, MF_MT_PIXEL_ASPECT_RATIO, (1 << 32) | 1)
        _attr_set_u32(in_type, MF_MT_DEFAULT_STRIDE, self.width * 4)
        _hr_check(_com_vcall(writer, 4, ctypes.c_long,
                             [wt.DWORD, ctypes.c_void_p, ctypes.c_void_p],
                             self.stream, in_type, None), "SetInputMediaType")

        if self.use_audio:
            self._open_audio(writer)
        _hr_check(_com_vcall(writer, 5, ctypes.c_long, []), "BeginWriting")
        self.started = True

    def _open_audio(self, writer):
        out_type = ctypes.c_void_p()
        _hr_check(mfplat.MFCreateMediaType(ctypes.byref(out_type)), "MFCreateMediaType audio out")
        _attr_set_guid(out_type, MF_MT_MAJOR_TYPE, MFMediaType_Audio)
        _attr_set_guid(out_type, MF_MT_SUBTYPE, MFAudioFormat_AAC)
        _attr_set_u32(out_type, MF_MT_AUDIO_BITS_PER_SAMPLE, 16)
        _attr_set_u32(out_type, MF_MT_AUDIO_SAMPLES_PER_SECOND, AUDIO_TARGET_SR)
        _attr_set_u32(out_type, MF_MT_AUDIO_NUM_CHANNELS, 2)
        _attr_set_u32(out_type, MF_MT_AUDIO_AVG_BYTES_PER_SECOND, 16000)
        self.audio_out_type = out_type
        stream_idx = wt.DWORD()
        _hr_check(_com_vcall(writer, 3, ctypes.c_long,
                             [ctypes.c_void_p, ctypes.POINTER(wt.DWORD)],
                             out_type, ctypes.byref(stream_idx)), "AddStream audio")
        self.audio_stream = stream_idx
        in_type = ctypes.c_void_p()
        _hr_check(mfplat.MFCreateMediaType(ctypes.byref(in_type)), "MFCreateMediaType audio in")
        self.audio_in_type = in_type
        _attr_set_guid(in_type, MF_MT_MAJOR_TYPE, MFMediaType_Audio)
        _attr_set_guid(in_type, MF_MT_SUBTYPE, MFAudioFormat_PCM)
        _attr_set_u32(in_type, MF_MT_AUDIO_BITS_PER_SAMPLE, 16)
        _attr_set_u32(in_type, MF_MT_AUDIO_SAMPLES_PER_SECOND, AUDIO_TARGET_SR)
        _attr_set_u32(in_type, MF_MT_AUDIO_NUM_CHANNELS, 2)
        _attr_set_u32(in_type, MF_MT_AUDIO_BLOCK_ALIGNMENT, 4)
        _attr_set_u32(in_type, MF_MT_AUDIO_AVG_BYTES_PER_SECOND, AUDIO_TARGET_SR * 4)
        _hr_check(_com_vcall(writer, 4, ctypes.c_long,
                             [wt.DWORD, ctypes.c_void_p, ctypes.c_void_p],
                             self.audio_stream.value, in_type, None), "SetInputMediaType audio")

    def _write_sample(self, stream_idx: int, data: bytes, t_ticks: int, dur_ticks: int):
        self._write_sample_src(stream_idx, data, len(data), t_ticks, dur_ticks)

    def _write_sample_src(self, stream_idx: int, src, size: int, t_ticks: int, dur_ticks: int):
        buf = ctypes.c_void_p()
        sample = ctypes.c_void_p()
        _hr_check(mfplat.MFCreateMemoryBuffer(size, ctypes.byref(buf)), "MFCreateMemoryBuffer")
        try:
            ptr = ctypes.c_void_p()
            max_len = wt.DWORD()
            cur_len = wt.DWORD()
            _hr_check(_com_vcall(
                buf, 3, ctypes.c_long,
                [ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(wt.DWORD),
                 ctypes.POINTER(wt.DWORD)],
                ctypes.byref(ptr), ctypes.byref(max_len), ctypes.byref(cur_len)), "Lock")
            ctypes.memmove(ptr, src, size)
            _hr_check(_com_vcall(buf, 4, ctypes.c_long, []), "Unlock")
            _hr_check(_com_vcall(buf, 6, ctypes.c_long, [wt.DWORD], size), "SetCurrentLength")
            _hr_check(mfplat.MFCreateSample(ctypes.byref(sample)), "MFCreateSample")
            _hr_check(_com_vcall(sample, 42, ctypes.c_long, [ctypes.c_void_p], buf), "AddBuffer")
            _hr_check(_com_vcall(sample, 36, ctypes.c_long, [ctypes.c_int64], t_ticks), "SetSampleTime")
            _hr_check(_com_vcall(sample, 38, ctypes.c_long, [ctypes.c_int64], dur_ticks), "SetSampleDuration")
            _hr_check(_com_vcall(self.writer, 6, ctypes.c_long,
                                 [wt.DWORD, ctypes.c_void_p], stream_idx, sample), "WriteSample")
        finally:
            _com_release(sample)
            _com_release(buf)

    def write(self, frame: bytes, t_sec: float, duration_sec: float):
        size = self.width * self.height * 4
        if len(frame) != size:
            raise ValueError(f"frame size {len(frame)} != {size}")
        t = int(max(0.0, t_sec) * 10_000_000)
        if t <= self.last_time:
            t = self.last_time + 1
        dur = max(1, int(duration_sec * 10_000_000))
        self._write_sample(self.stream.value, frame, t, dur)
        self.last_time = t
        self.frames += 1

    def write_bits(self, bits_ptr, t_sec: float, duration_sec: float):
        """直接从 GdiGrabber 的 DIB 内存写入编码器，省掉每帧 bytes 分配和一次 8 MB 拷贝。"""
        size = self.width * self.height * 4
        t = int(max(0.0, t_sec) * 10_000_000)
        if t <= self.last_time:
            t = self.last_time + 1
        dur = max(1, int(duration_sec * 10_000_000))
        src = ctypes.c_void_p(bits_ptr) if isinstance(bits_ptr, int) else bits_ptr
        self._write_sample_src(self.stream.value, src, size, t, dur)
        self.last_time = t
        self.frames += 1

    def write_audio(self, pcm: bytes, t_sec: float, frames: int):
        if not self.use_audio or frames <= 0:
            return
        pcm = pcm[:frames * 4]
        if len(pcm) < frames * 4:
            frames = len(pcm) // 4
            pcm = pcm[:frames * 4]
        if frames <= 0:
            return
        t = max(0, int(max(0.0, t_sec) * 10_000_000))
        dur = max(1, int(round(frames * 10_000_000.0 / AUDIO_TARGET_SR)))
        self._write_sample(self.audio_stream.value, pcm, t, dur)
        self.audio_chunks += 1

    def close(self):
        if self.started and self.writer:
            try:
                _com_vcall(self.writer, 11, ctypes.c_long, [])
            except Exception:
                logging.exception("结束编码失败")
            self.started = False
        for obj in (self.audio_in_type, self.audio_out_type, self.in_type, self.out_type, self.writer):
            _com_release(obj)
        self.audio_in_type = self.audio_out_type = self.in_type = self.out_type = self.writer = None


class ScreenRecorder(threading.Thread):
    """后台录屏线程：GDI 抓屏 + H.264/AAC MP4；支持暂停/继续、分段、系统声音/麦克风、摄像头画中画。"""

    AUDIO_CHUNK_BYTES = 3840  # 20 ms @ 48 kHz stereo s16le

    def __init__(self, x: int, y: int, w: int, h: int, path: Path | str,
                 fps: int = 30, bitrate: int | None = None,
                 audio_system: bool = False, audio_mic: bool = False,
                 camera_pip: bool = False):
        super().__init__(daemon=True, name="screen-recorder")
        self.x, self.y = int(x), int(y)
        raw_w, raw_h = int(w), int(h)
        self.w = max(2, raw_w - (raw_w & 1))
        self.h = max(2, raw_h - (raw_h & 1))
        self.fps = fps
        self.path = Path(path)
        self.out_dir = self.path.parent
        self.tmp_path = self.path.with_name(self.path.stem + ".tmp.mp4")
        self.bitrate = bitrate
        self.audio_system = bool(audio_system)
        self.audio_mic = bool(audio_mic)
        self.camera_pip = bool(camera_pip)
        self.audio_enabled = False
        self.camera_active = False
        self.segment_no = 1
        self.saved_segments: list[dict] = []
        self.last_segment_frames = 0
        self.frames = 0
        self.error: str | None = None
        self.output_path: str | None = None
        self.done = threading.Event()
        self._stop_evt = threading.Event()
        self._pause_evt = threading.Event()
        self._split_evt = threading.Event()
        self._lock = threading.Lock()
        self._t0: float | None = None
        self._pause_started: float | None = None
        self._paused_total = 0.0
        self._camera = None
        self._captures = []

    @property
    def paused(self) -> bool:
        return self._pause_evt.is_set()

    def pause(self):
        with self._lock:
            if self._t0 is not None and not self._pause_evt.is_set():
                self._pause_started = time.perf_counter()
                self._pause_evt.set()

    def resume(self):
        with self._lock:
            if self._pause_evt.is_set():
                if self._pause_started is not None:
                    self._paused_total += time.perf_counter() - self._pause_started
                    self._pause_started = None
                self._pause_evt.clear()

    def toggle_pause(self) -> bool:
        if self.paused:
            self.resume()
            return False
        self.pause()
        return True

    def stop(self):
        self._stop_evt.set()

    def split(self):
        """结束当前分段并立即开始下一段（同一录制会话，共享选区/音频/摄像头）。"""
        if self.done.is_set() or self._stop_evt.is_set():
            return
        if self.paused:
            self.resume()
        self._split_evt.set()

    def elapsed(self) -> float:
        with self._lock:
            if self._t0 is None:
                return 0.0
            now = time.perf_counter()
            paused = self._paused_total
            if self._pause_started is not None:
                paused += now - self._pause_started
            return max(0.0, now - self._t0 - paused)

    @staticmethod
    def _tmp_for(path: Path) -> Path:
        return path.with_name(path.stem + ".tmp.mp4")

    def _open_recorder(self, path: Path):
        tmp = self._tmp_for(path)
        try:
            if tmp.exists():
                tmp.unlink()
        except OSError:
            pass
        want_audio = bool(self._captures)
        rec = _MfRecorder(tmp, self.w, self.h, self.fps, self.bitrate, audio=want_audio)
        try:
            rec.open()
            self.audio_enabled = want_audio
            return rec, tmp
        except Exception:
            try:
                rec.close()
            except Exception:
                pass
            try:
                if tmp.exists():
                    tmp.unlink()
            except OSError:
                pass
            if want_audio:
                logging.warning("音频编码初始化失败，回退为无声录屏", exc_info=True)
                rec2 = _MfRecorder(tmp, self.w, self.h, self.fps, self.bitrate, audio=False)
                rec2.open()
                self.audio_enabled = False
                return rec2, tmp
            raise

    @staticmethod
    def _finish_segment(rec: _MfRecorder, path: Path, tmp: Path) -> dict:
        seg_frames = rec.frames
        try:
            rec.close()
        except Exception:
            logging.exception("关闭分段编码器失败")
        if seg_frames > 0 and tmp.exists() and tmp.stat().st_size > 0:
            try:
                os.replace(tmp, path)
                return {"path": str(path), "frames": seg_frames, "error": None}
            except OSError as e:
                return {"path": str(path), "frames": seg_frames, "error": f"保存录屏失败：{e}"}
        try:
            if tmp.exists():
                tmp.unlink()
        except OSError:
            pass
        return {"path": str(path), "frames": seg_frames, "error": "未录制到有效画面"}

    def _drop_capture(self, cap):
        try:
            self._captures.remove(cap)
        except ValueError:
            pass
        try:
            cap.close()
        except Exception:
            pass

    def _drain_audio(self):
        for cap in list(self._captures):
            try:
                cap.read_pcm()
            except Exception as e:
                logging.warning("%s采集读取失败：%s", cap.desc, e)
                self._drop_capture(cap)

    def _read_audio(self) -> bytes:
        pcm = b""
        for cap in list(self._captures):
            try:
                b = cap.read_pcm()
            except Exception as e:
                logging.warning("%s采集读取失败：%s", cap.desc, e)
                self._drop_capture(cap)
                continue
            if b:
                pcm = b if not pcm else _mix_pcm(pcm, b)
        return pcm

    @staticmethod
    def _flush_audio(rec: _MfRecorder, pending: bytearray, base: float | None,
                     written_frames: int, now_elapsed: float, flush_all: bool):
        if not rec.use_audio or not pending:
            return base, written_frames
        chunk_size = ScreenRecorder.AUDIO_CHUNK_BYTES
        while len(pending) >= chunk_size or (flush_all and len(pending) >= 4):
            if len(pending) >= chunk_size:
                chunk = bytes(pending[:chunk_size])
                del pending[:chunk_size]
            else:
                n = len(pending) // 4 * 4
                if n <= 0:
                    pending.clear()
                    break
                chunk = bytes(pending[:n])
                del pending[:n]
            frames = len(chunk) // 4
            if frames <= 0:
                continue
            if base is None:
                base = max(0.0, now_elapsed - frames / float(AUDIO_TARGET_SR))
            t_audio = base + written_frames / float(AUDIO_TARGET_SR)
            try:
                rec.write_audio(chunk, t_audio, frames)
            except Exception:
                logging.warning("写入音轨失败，后续按无声视频继续", exc_info=True)
                rec.use_audio = False
                pending.clear()
                break
            written_frames += frames
        return base, written_frames

    def run(self):
        ole_ok = False
        mf_ok = False
        grabber = None
        seg_rec = None
        seg_path = self.path
        seg_tmp = self.tmp_path
        cam = None
        scaler = None
        self._captures = []
        try:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            _hr_check(ole32.CoInitializeEx(None, 2), "CoInitializeEx")
            ole_ok = True
            _hr_check(mfplat.MFStartup(MF_VERSION, MFSTARTUP_FULL), "MFStartup")
            mf_ok = True

            if self.audio_system:
                try:
                    cap = _WasapiCapture(True).open()
                    self._captures.append(cap)
                    logging.info("系统声音采集已启动")
                except Exception as e:
                    logging.warning("系统声音采集不可用：%s", e)
            if self.audio_mic:
                try:
                    cap = _WasapiCapture(False).open()
                    self._captures.append(cap)
                    logging.info("麦克风采集已启动")
                except Exception as e:
                    logging.warning("麦克风采集不可用（可能被隐私权限禁用）：%s", e)
            if self.camera_pip:
                cam = CameraCapture()
                cam.start()
                self._camera = cam
                scaler = _BgraScaler()

            grabber = GdiGrabber(self.x, self.y, self.w, self.h)
            seg_rec, seg_tmp = self._open_recorder(seg_path)
            self.tmp_path = seg_tmp
            with self._lock:
                self._t0 = time.perf_counter()
                self._paused_total = 0.0
                self._pause_started = None
            frame_dur = 1.0 / self.fps
            next_frame = time.perf_counter()
            last_ts = -1.0
            seg_audio_base: float | None = None
            audio_written = 0
            audio_pending = bytearray()
            cam_last_log = 0.0
            while not self._stop_evt.is_set():
                if self._split_evt.is_set():
                    self._split_evt.clear()
                    if seg_rec is not None:
                        seg_audio_base, audio_written = self._flush_audio(
                            seg_rec, audio_pending, seg_audio_base, audio_written,
                            self.elapsed(), flush_all=True)
                        res = self._finish_segment(seg_rec, seg_path, seg_tmp)
                        if res["frames"] > 0:
                            self.frames += res["frames"]
                            self.saved_segments.append(res)
                            logging.info("录屏分段 #%d 已保存 %s frames=%s error=%s",
                                         self.segment_no, res["path"], res["frames"], res["error"])
                        seg_rec = None
                    self.segment_no += 1
                    seg_path = make_recording_path(self.out_dir)
                    seg_rec, seg_tmp = self._open_recorder(seg_path)
                    self.tmp_path = seg_tmp
                    with self._lock:
                        self._t0 = time.perf_counter()
                        self._paused_total = 0.0
                        self._pause_started = None
                        self._pause_evt.clear()
                    seg_audio_base = None
                    audio_written = 0
                    audio_pending.clear()
                    last_ts = -1.0
                    next_frame = time.perf_counter()
                    logging.info("开始录屏分段 #%d -> %s", self.segment_no, seg_path)
                    continue
                if self._pause_evt.is_set():
                    self._drain_audio()
                    time.sleep(0.02)
                    next_frame = time.perf_counter()
                    continue
                now = time.perf_counter()
                if now < next_frame:
                    time.sleep(min(0.008, max(0.001, next_frame - now)))
                    continue
                grabber.capture()
                ts = self.elapsed()
                if ts <= last_ts:
                    ts = last_ts + 0.0001
                wrote_frame = False
                if cam is not None and scaler is not None:
                    cf = cam.get_frame()
                    if cf is not None:
                        frame = bytearray(ctypes.string_at(grabber.bits, grabber.size))
                        if _composite_pip(frame, self.w, self.h, cf, scaler):
                            self.camera_active = True
                            if not cam_last_log:
                                cam_last_log = now
                        else:
                            cam_last_log = now
                        seg_rec.write(frame, ts, frame_dur)
                        wrote_frame = True
                if not wrote_frame:
                    seg_rec.write_bits(grabber.bits, ts, frame_dur)
                last_ts = ts
                next_frame += frame_dur
                if next_frame < now - 0.25:
                    next_frame = now + frame_dur
                if seg_rec.use_audio:
                    pcm = self._read_audio()
                    if pcm:
                        audio_pending.extend(pcm)
                    seg_audio_base, audio_written = self._flush_audio(
                        seg_rec, audio_pending, seg_audio_base, audio_written,
                        self.elapsed(), flush_all=False)

            # 正常停止：冲刷音频并完成最后一段
            if seg_rec is not None:
                seg_audio_base, audio_written = self._flush_audio(
                    seg_rec, audio_pending, seg_audio_base, audio_written,
                    self.elapsed(), flush_all=True)
                res = self._finish_segment(seg_rec, seg_path, seg_tmp)
                seg_rec = None
                self.frames += res["frames"]
                self.last_segment_frames = res["frames"]
                if res["error"] == "未录制到有效画面":
                    if not self.saved_segments:
                        self.error = "未录制到有效画面"
                    else:
                        self.output_path = None
                elif res["error"]:
                    self.error = res["error"]
                else:
                    self.output_path = res["path"]
        except Exception as e:
            logging.exception("录屏线程失败")
            self.error = str(e) or type(e).__name__
            if seg_rec is not None:
                try:
                    seg_rec.close()
                except Exception:
                    pass
            try:
                tmp = self._tmp_for(seg_path)
                if tmp.exists():
                    tmp.unlink()
            except OSError:
                pass
        finally:
            if self._camera is not None:
                try:
                    self._camera.stop()
                    self._camera.join(timeout=1.0)
                except Exception:
                    pass
                self._camera = None
            if scaler is not None:
                try:
                    scaler.close()
                except Exception:
                    pass
            for cap in list(getattr(self, "_captures", [])):
                try:
                    cap.close()
                except Exception:
                    pass
            if grabber is not None:
                try:
                    grabber.close()
                except Exception:
                    pass
            if mf_ok:
                try:
                    mfplat.MFShutdown()
                except Exception:
                    pass
            if ole_ok:
                try:
                    ole32.CoUninitialize()
                except Exception:
                    pass
            if self.error:
                try:
                    if self.tmp_path.exists():
                        self.tmp_path.unlink()
                except OSError:
                    pass
            self.done.set()


def make_recording_path(directory: Path | None = None) -> Path:
    """生成不重名的录屏输出路径：默认 用户目录\\Videos\\SnapSeek\\SnapSeek_YYYYMMDD_HHMMSS.mp4。"""
    out_dir = Path(directory) if directory is not None else REC_DIR
    out_dir.mkdir(parents=True, exist_ok=True)
    base = time.strftime("SnapSeek_%Y%m%d_%H%M%S")
    p = out_dir / f"{base}.mp4"
    n = 1
    while p.exists():
        p = out_dir / f"{base}_{n}.mp4"
        n += 1
    return p


# ==========================================================================
# 手写 PNG 编码（24 位 RGB，无外部依赖）
# ==========================================================================
def _png_chunk(tag: bytes, data: bytes) -> bytes:
    return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)


def rgb_to_png(rgb: bytes, w: int, h: int, level: int = 1) -> bytes:
    """把 RGB 字节串编码为 PNG（每行使用 filter 0，压缩级别 1 以速度优先）。"""
    stride = w * 3
    raw = bytearray()
    for row in range(h):
        raw.append(0)
        raw += rgb[row * stride:(row + 1) * stride]
    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)  # 8bit, color type 2 (RGB)
    return (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"IDAT", zlib.compress(bytes(raw), level))
        + _png_chunk(b"IEND", b"")
    )


def rgb_to_ppm(rgb: bytes, w: int, h: int) -> bytes:
    """生成 P6 二进制 PPM（Tk 8.6 PhotoImage 原生支持）；免压缩，加载比 PNG 快一个量级。"""
    return b"P6\n%d %d\n255\n" % (w, h) + bytes(rgb)


def _bgra_to_rgb(buf: bytes, n: int) -> bytes:
    """把自上而下的 32 位 BGRA 缓冲重排为 24 位 RGB（切片赋值，C 级速度）。"""
    rgb = bytearray(n * 3)
    rgb[0::3] = buf[2::4]
    rgb[1::3] = buf[1::4]
    rgb[2::3] = buf[0::4]
    return bytes(rgb)


def scale_rgb_smooth(rgb: bytes, w: int, h: int, nw: int, nh: int) -> bytes:
    """用 GDI StretchBlt（HALFTONE 平滑模式）把 RGB 缩放到 nw×nh，返回 RGB 字节串。
    纯标准库实现，耗时在 C 层完成，适合贴图滚轮缩放动画。"""
    if nw <= 0 or nh <= 0:
        raise ValueError("目标尺寸必须为正数")
    if (nw, nh) == (w, h):
        return rgb
    hdc_screen = user32.GetDC(None)
    src_dc = gdi32.CreateCompatibleDC(hdc_screen)
    dst_dc = gdi32.CreateCompatibleDC(hdc_screen)
    if not hdc_screen or not src_dc or not dst_dc:
        raise OSError("无法创建 GDI 设备上下文")
    hbmp_src = hbmp_dst = None
    old_src = old_dst = None
    try:
        bi_src = BITMAPINFO()
        bi_src.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi_src.bmiHeader.biWidth = w
        bi_src.bmiHeader.biHeight = -h
        bi_src.bmiHeader.biPlanes = 1
        bi_src.bmiHeader.biBitCount = 32
        bi_src.bmiHeader.biCompression = 0
        bits_src = c_void()
        hbmp_src = gdi32.CreateDIBSection(src_dc, ctypes.byref(bi_src), 0,
                                          ctypes.byref(bits_src), None, 0)
        if not hbmp_src:
            raise OSError("CreateDIBSection(src) 失败")
        old_src = gdi32.SelectObject(src_dc, hbmp_src)
        n = w * h
        bgra = bytearray(n * 4)
        bgra[0::4] = rgb[2::3]
        bgra[1::4] = rgb[1::3]
        bgra[2::4] = rgb[0::3]
        bgra[3::4] = b"\xff" * n
        ctypes.memmove(bits_src, bytes(bgra), n * 4)

        bi_dst = BITMAPINFO()
        bi_dst.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi_dst.bmiHeader.biWidth = nw
        bi_dst.bmiHeader.biHeight = -nh
        bi_dst.bmiHeader.biPlanes = 1
        bi_dst.bmiHeader.biBitCount = 32
        bi_dst.bmiHeader.biCompression = 0
        bits_dst = c_void()
        hbmp_dst = gdi32.CreateDIBSection(dst_dc, ctypes.byref(bi_dst), 0,
                                          ctypes.byref(bits_dst), None, 0)
        if not hbmp_dst:
            raise OSError("CreateDIBSection(dst) 失败")
        old_dst = gdi32.SelectObject(dst_dc, hbmp_dst)
        # HALFTONE=4：高质量平滑插值；设一次刷子原点避免图案偏移
        gdi32.SetStretchBltMode(dst_dc, 4)
        gdi32.SetBrushOrgEx(dst_dc, 0, 0, None)
        ok = gdi32.StretchBlt(dst_dc, 0, 0, nw, nh, src_dc, 0, 0, w, h, SRCCOPY)
        if not ok:
            raise OSError("StretchBlt 失败")
        buf = ctypes.string_at(bits_dst, nw * nh * 4)
    finally:
        if old_src:
            gdi32.SelectObject(src_dc, old_src)
        if old_dst:
            gdi32.SelectObject(dst_dc, old_dst)
        if hbmp_src:
            gdi32.DeleteObject(hbmp_src)
        if hbmp_dst:
            gdi32.DeleteObject(hbmp_dst)
        gdi32.DeleteDC(src_dc)
        gdi32.DeleteDC(dst_dc)
        user32.ReleaseDC(None, hdc_screen)
    return _bgra_to_rgb(buf, nw * nh)


def crop_rgb(rgb: bytes, w: int, x: int, y: int, cw: int, ch: int) -> bytes:
    """从 RGB 大图中裁剪 (x, y, cw, ch) 区域。"""
    rs = w * 3
    cs = cw * 3
    out = bytearray(cw * ch * 3)
    for row in range(ch):
        src = (y + row) * rs + x * 3
        out[row * cs:(row + 1) * cs] = rgb[src:src + cs]
    return bytes(out)


# ==========================================================================
# 图像变换（贴图镜像 / 旋转）
# ==========================================================================
def flip_h(rgb: bytes, w: int, h: int) -> bytes:
    """左右镜像。"""
    rs = w * 3
    out = bytearray(len(rgb))
    for y in range(h):
        row = rgb[y * rs:(y + 1) * rs]
        out[y * rs:(y + 1) * rs:3] = row[rs - 3::-3]
        out[y * rs + 1:(y + 1) * rs:3] = row[rs - 2::-3]
        out[y * rs + 2:(y + 1) * rs:3] = row[rs - 1::-3]
    return bytes(out)


def flip_v(rgb: bytes, w: int, h: int) -> bytes:
    """上下镜像。"""
    rs = w * 3
    return b"".join(rgb[(h - 1 - y) * rs:(h - y) * rs] for y in range(h))


def rotate90_cw(rgb: bytes, w: int, h: int) -> tuple[bytes, int, int]:
    """顺时针旋转 90°，返回 (新像素, 新宽=原高, 新高=原宽)。"""
    nw, nh = h, w
    out = bytearray(nw * nh * 3)
    for y2 in range(nh):  # y2 为原图列号，对应新图的一行
        base = y2 * nw * 3
        start = ((h - 1) * w + y2) * 3
        out[base:base + nw * 3:3] = rgb[start::-w * 3]
        out[base + 1:base + nw * 3:3] = rgb[start + 1::-w * 3]
        out[base + 2:base + nw * 3:3] = rgb[start + 2::-w * 3]
    return bytes(out), nw, nh


# ==========================================================================
# 标注光栅化（纯 Python 像素运算）
# ==========================================================================
def _hex_rgb(color: str) -> tuple[int, int, int]:
    c = color.lstrip("#")
    return int(c[0:2], 16), int(c[2:4], 16), int(c[4:6], 16)


def _ring_contrast(color: str) -> str:
    """按色点亮度选内部选中环的对比色：深/饱和色点用白环，浅色点（黄、白）用深色环。"""
    try:
        r, g, b = _hex_rgb(color)
    except (ValueError, IndexError):
        return "#FFFFFF"
    lum = 0.299 * r + 0.587 * g + 0.114 * b
    return "#1F2329" if lum > 180 else "#FFFFFF"


def _put_px(buf: bytearray, idx: int, color: tuple[int, int, int], alpha: float) -> None:
    r, g, b = color
    if alpha >= 1.0:
        buf[idx] = r
        buf[idx + 1] = g
        buf[idx + 2] = b
    else:
        ia = 1.0 - alpha
        buf[idx] = int(buf[idx] * ia + r * alpha)
        buf[idx + 1] = int(buf[idx + 1] * ia + g * alpha)
        buf[idx + 2] = int(buf[idx + 2] * ia + b * alpha)


def _stamp_disc(buf, w, h, cx, cy, r, color, alpha=1.0):
    """以 (cx, cy) 为圆心盖一个半径 r 的实心圆，用作粗线画笔。"""
    if r < 0.5:
        r = 0.5
    x0 = max(0, int(cx - r))
    x1 = min(w - 1, int(cx + r) + 1)
    y0 = max(0, int(cy - r - 1))
    y1 = min(h - 1, int(cy + r + 1))
    r2 = r * r + 0.25
    for yy in range(y0, y1 + 1):
        dy = yy - cy
        base = yy * w * 3
        for xx in range(x0, x1 + 1):
            dx = xx - cx
            if dx * dx + dy * dy <= r2:
                _put_px(buf, base + xx * 3, color, alpha)


def _draw_line(buf, w, h, x0, y0, x1, y1, thick, color, alpha=1.0):
    """沿线段步进盖圆，得到圆头粗线。"""
    r = thick / 2.0
    dist = math.hypot(x1 - x0, y1 - y0)
    steps = max(1, int(dist / max(0.7, r * 0.5)))
    for i in range(steps + 1):
        t = i / steps
        _stamp_disc(buf, w, h, x0 + (x1 - x0) * t, y0 + (y1 - y0) * t, r, color, alpha)


def _cross(ax, ay, bx, by, px, py):
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax)


def _fill_triangle(buf, w, h, p1, p2, p3, color):
    xs = (p1[0], p2[0], p3[0])
    ys = (p1[1], p2[1], p3[1])
    x0, x1 = max(0, int(min(xs))), min(w - 1, int(max(xs)) + 1)
    y0, y1 = max(0, int(min(ys))), min(h - 1, int(max(ys)) + 1)
    for yy in range(y0, y1 + 1):
        base = yy * w * 3
        for xx in range(x0, x1 + 1):
            d1 = _cross(p1[0], p1[1], p2[0], p2[1], xx, yy)
            d2 = _cross(p2[0], p2[1], p3[0], p3[1], xx, yy)
            d3 = _cross(p3[0], p3[1], p1[0], p1[1], xx, yy)
            if (d1 >= 0 and d2 >= 0 and d3 >= 0) or (d1 <= 0 and d2 <= 0 and d3 <= 0):
                _put_px(buf, base + xx * 3, color, 1.0)


def _mosaic(buf, w, h, x0, y0, x1, y1, block=MOSAIC_BLOCK):
    """马赛克：按 block×block 分块取均值后整块回填。"""
    for by in range(y0, y1 + 1, block):
        ey = min(by + block, y1 + 1)
        for bx in range(x0, x1 + 1, block):
            ex = min(bx + block, x1 + 1)
            sr = sg = sb = cnt = 0
            for yy in range(by, ey):
                base = yy * w * 3
                for xx in range(bx, ex):
                    i = base + xx * 3
                    sr += buf[i]
                    sg += buf[i + 1]
                    sb += buf[i + 2]
                    cnt += 1
            r, g, b = sr // cnt, sg // cnt, sb // cnt
            n = ex - bx
            rb, gb, bb = bytes([r]) * n, bytes([g]) * n, bytes([b]) * n
            for yy in range(by, ey):
                s = (yy * w + bx) * 3
                e = (yy * w + ex) * 3
                buf[s:e:3] = rb
                buf[s + 1:e:3] = gb
                buf[s + 2:e:3] = bb


# ---- 文字标注光栅化：GDI 抗锯齿灰度遮罩 ----
DT_LEFT = 0x0000
DT_TOP = 0x0000
DT_SINGLELINE = 0x0020
DT_NOPREFIX = 0x0800
DT_CALCRECT = 0x0400
ANTIALIASED_QUALITY = 4
TRANSPARENT_BKMODE = 1
gdi32.CreateFontW.argtypes = [ctypes.c_int] * 5 + [wt.DWORD] * 8 + [wt.LPCWSTR]
gdi32.CreateFontW.restype = c_void
gdi32.SetBkMode.argtypes = [c_void, ctypes.c_int]
gdi32.SetBkMode.restype = ctypes.c_int
gdi32.SetTextColor.argtypes = [c_void, wt.DWORD]
gdi32.SetTextColor.restype = wt.DWORD
user32.DrawTextW.argtypes = [c_void, wt.LPCWSTR, ctypes.c_int, ctypes.POINTER(wt.RECT), wt.UINT]
user32.DrawTextW.restype = ctypes.c_int


def _gdi_font(size_px: int, face: str = ANN_FONT_FACE):
    return gdi32.CreateFontW(-int(size_px), 0, 0, 0, 400, 0, 0, 0, 1, 0, 0,
                             ANTIALIASED_QUALITY, 0, face)


def measure_text_px(text: str, size_px: int = ANN_TEXT_SIZE, face: str = ANN_FONT_FACE) -> tuple[int, int]:
    """用 GDI DrawTextW 量取单行文字像素尺寸（与最终光栅化保持同一字体口径）。"""
    hdc = gdi32.CreateCompatibleDC(None)
    if not hdc:
        return max(1, len(text) * size_px), size_px + 4
    hfont = _gdi_font(size_px, face)
    old = gdi32.SelectObject(hdc, hfont) if hfont else None
    try:
        rc = wt.RECT(0, 0, 0, 0)
        user32.DrawTextW(hdc, text, -1, ctypes.byref(rc),
                         DT_LEFT | DT_TOP | DT_SINGLELINE | DT_NOPREFIX | DT_CALCRECT)
        return max(1, rc.right - rc.left), max(1, rc.bottom - rc.top)
    finally:
        if old:
            gdi32.SelectObject(hdc, old)
        if hfont:
            gdi32.DeleteObject(hfont)
        gdi32.DeleteDC(hdc)


def draw_text_alpha(text: str, size_px: int = ANN_TEXT_SIZE, face: str = ANN_FONT_FACE) -> tuple[bytes, int, int]:
    """把单行文字渲染为 8 位抗锯齿灰度遮罩，返回 (alpha, w, h)。"""
    w, h = measure_text_px(text, size_px, face)
    hdc = gdi32.CreateCompatibleDC(None)
    if not hdc:
        return bytes(w * h), w, h
    hbmp = None
    old = None
    oldf = None
    hfont = None
    try:
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth = w
        bi.bmiHeader.biHeight = -h  # 自上而下
        bi.bmiHeader.biPlanes = 1
        bi.bmiHeader.biBitCount = 32
        bi.bmiHeader.biCompression = 0
        bits = c_void()
        hbmp = gdi32.CreateDIBSection(hdc, ctypes.byref(bi), 0, ctypes.byref(bits), None, 0)
        if not hbmp:
            return bytes(w * h), w, h
        old = gdi32.SelectObject(hdc, hbmp)
        ctypes.memset(bits, 0, w * h * 4)
        hfont = _gdi_font(size_px, face)
        oldf = gdi32.SelectObject(hdc, hfont)
        gdi32.SetBkMode(hdc, TRANSPARENT_BKMODE)
        gdi32.SetTextColor(hdc, 0x00FFFFFF)
        rc = wt.RECT(0, 0, w, h)
        user32.DrawTextW(hdc, text, -1, ctypes.byref(rc), DT_LEFT | DT_TOP | DT_SINGLELINE | DT_NOPREFIX)
        raw = ctypes.string_at(bits, w * h * 4)
    finally:
        if oldf:
            gdi32.SelectObject(hdc, oldf)
        if hfont:
            gdi32.DeleteObject(hfont)
        if old:
            gdi32.SelectObject(hdc, old)
        if hbmp:
            gdi32.DeleteObject(hbmp)
        gdi32.DeleteDC(hdc)
    # 32 位 DIB 为 BGRA；灰度抗锯齿下三通道相等，取 R 通道即覆盖率
    return bytes(raw[2::4]), w, h


def rasterize_shape(buf: bytearray, w: int, h: int, shape: dict) -> None:
    """把一条标注记录画进 RGB 缓冲区（原地修改）。坐标为裁剪图像素坐标。"""
    tool = shape["tool"]
    color = _hex_rgb(shape["color"])
    if tool in ("rect", "ellipse", "mosaic"):
        xa, xb = sorted((shape["x0"], shape["x1"]))
        ya, yb = sorted((shape["y0"], shape["y1"]))
        x0, x1 = max(0, xa), min(w - 1, xb)
        y0, y1 = max(0, ya), min(h - 1, yb)
        if x1 < x0 or y1 < y0:
            return
        if tool == "mosaic":
            _mosaic(buf, w, h, x0, y0, x1, y1)
        elif tool == "rect":
            th = shape.get("width", 3)
            _draw_line(buf, w, h, x0, y0, x1, y0, th, color)
            _draw_line(buf, w, h, x1, y0, x1, y1, th, color)
            _draw_line(buf, w, h, x1, y1, x0, y1, th, color)
            _draw_line(buf, w, h, x0, y1, x0, y0, th, color)
        else:
            th = shape.get("width", 3)
            cx, cy = (x0 + x1) / 2.0, (y0 + y1) / 2.0
            rx, ry = (x1 - x0) / 2.0, (y1 - y0) / 2.0
            steps = max(16, int(max(rx, ry) * 3))
            for i in range(steps + 1):
                a = 2 * math.pi * i / steps
                _stamp_disc(buf, w, h, cx + rx * math.cos(a), cy + ry * math.sin(a),
                            th / 2.0, color)
    elif tool in ("pen", "marker"):
        pts = shape["pts"]
        th = shape.get("width", 3)
        if len(pts) < 2:
            return
        if tool == "pen":
            for i in range(0, len(pts) - 2, 2):
                _draw_line(buf, w, h, pts[i], pts[i + 1], pts[i + 2], pts[i + 3], th, color, 1.0)
        else:
            # 荧光笔必须整笔只混合一次 40% 透明度：先画 1 值遮罩再统一混合，
            # 否则 _draw_line 的圆章逐段叠色会让笔迹中心变成 87% 不透明且节外生深斑。
            r = th / 2.0
            xs, ys = pts[0::2], pts[1::2]
            bx0 = max(0, int(min(xs) - r - 1))
            by0 = max(0, int(min(ys) - r - 1))
            bx1 = min(w - 1, int(max(xs) + r + 1))
            by1 = min(h - 1, int(max(ys) + r + 1))
            bw, bh = bx1 - bx0 + 1, by1 - by0 + 1
            if bw <= 0 or bh <= 0:
                return
            m = bytearray(bw * bh * 3)
            if len(pts) >= 4:
                for i in range(0, len(pts) - 2, 2):
                    _draw_line(m, bw, bh, pts[i] - bx0, pts[i + 1] - by0,
                               pts[i + 2] - bx0, pts[i + 3] - by0, th, (255, 255, 255), 1.0)
            else:
                _draw_line(m, bw, bh, xs[0] - bx0, ys[0] - by0, xs[0] - bx0, ys[0] - by0,
                           th, (255, 255, 255), 1.0)
            offs = [k * 3 for k in range(bw * bh) if m[3 * k]]
            for o in offs:
                yy, xx = divmod(o // 3, bw)
                _put_px(buf, ((by0 + yy) * w + bx0 + xx) * 3, color, 0.4)
    elif tool == "line":
        _draw_line(buf, w, h, shape["x0"], shape["y0"], shape["x1"], shape["y1"],
                   shape.get("width", 3), color)
    elif tool == "arrow":
        x0, y0, x1, y1 = shape["x0"], shape["y0"], shape["x1"], shape["y1"]
        th = shape.get("width", 3)
        dx, dy = x1 - x0, y1 - y0
        dist = math.hypot(dx, dy)
        if dist < 1:
            return
        ux, uy = dx / dist, dy / dist
        head = min(max(12.0, th * 4.0), dist * 0.7)
        bx, by = x1 - ux * head, y1 - uy * head
        _draw_line(buf, w, h, x0, y0, bx, by, th, color)
        px, py = -uy, ux
        half = head * 0.42
        _fill_triangle(buf, w, h, (x1, y1),
                       (bx + px * half, by + py * half),
                       (bx - px * half, by - py * half), color)
    elif tool == "text":
        text = shape.get("text") or ""
        if not text:
            return
        x, y = int(round(shape["x"])), int(round(shape["y"]))
        alpha, tw, th = draw_text_alpha(text, shape.get("size", ANN_TEXT_SIZE))
        for ty in range(th):
            by = y + ty
            if by < 0 or by >= h:
                continue
            arow = ty * tw
            brow = by * w * 3
            for tx in range(tw):
                a = alpha[arow + tx]
                if not a:
                    continue
                bx = x + tx
                if 0 <= bx < w:
                    _put_px(buf, brow + bx * 3, color, a / 255.0)


# ==========================================================================
# 表达式求值 / 文件拖放数据（Listary 风格能力）
# ==========================================================================
_CALC_BINOPS = {
    ast.Add: lambda a, b: a + b,
    ast.Sub: lambda a, b: a - b,
    ast.Mult: lambda a, b: a * b,
    ast.Div: lambda a, b: a / b,
    ast.Mod: lambda a, b: a % b,
    ast.Pow: lambda a, b: a ** b,
}


def calc_lookup(text: str) -> str | None:
    """若 text 是纯算术表达式，返回格式化结果字符串；否则返回 None。
    用 AST 白名单求值，不调用 eval，杜绝代码执行风险。"""
    expr = text.strip()
    if not expr or len(expr) > 80 or not _CALC_RE.match(expr):
        return None
    if not any(op in expr for op in "+-*/%"):
        return None
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None

    def ev(node):
        if isinstance(node, ast.Expression):
            return ev(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) \
                and not isinstance(node.value, bool):
            return node.value
        if isinstance(node, ast.BinOp) and type(node.op) in _CALC_BINOPS:
            left, right = ev(node.left), ev(node.right)
            if isinstance(node.op, ast.Pow) and (abs(right) > 200 or abs(left) > 1e6):
                raise ValueError("exponent too big")
            return _CALC_BINOPS[type(node.op)](left, right)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            v = ev(node.operand)
            return v if isinstance(node.op, ast.UAdd) else -v
        raise ValueError("unsupported node")

    try:
        val = ev(tree)
    except (ValueError, ZeroDivisionError, OverflowError, TypeError):
        return None
    if isinstance(val, complex) or not math.isfinite(float(val)):
        return None
    if isinstance(val, int):
        return str(val)
    return f"{val:.10g}"


def build_dropfiles(paths: list[str]) -> bytes:
    """构造 CF_HDROP 数据块：DROPFILES(20 字节) + UTF-16LE 双 \\0 结尾路径表。"""
    files = ("\0".join(paths) + "\0\0").encode("utf-16-le")
    header = struct.pack("<IiiII", 20, 0, 0, 0, 1)  # pFiles=20, pt=(0,0), fNC=0, fWide=1
    return header + files


def save_png_file(png: bytes) -> tuple[bool, str]:
    """把 PNG 字节保存到图片目录（shot_时间戳.png），返回 (成功, 路径或错误信息)。"""
    try:
        SHOT_DIR.mkdir(parents=True, exist_ok=True)
        base = time.strftime("shot_%Y%m%d_%H%M%S")
        path = SHOT_DIR / f"{base}.png"
        n = 1
        while path.exists():
            path = SHOT_DIR / f"{base}_{n}.png"
            n += 1
        path.write_bytes(png)
        return True, str(path)
    except OSError as e:
        return False, str(e)


# ==========================================================================
# 剪贴板
# ==========================================================================
def _alloc_global(data: bytes):
    h = kernel32.GlobalAlloc(GMEM_MOVEABLE, len(data))
    if not h:
        return None
    p = kernel32.GlobalLock(h)
    if p:
        ctypes.memmove(p, data, len(data))
        kernel32.GlobalUnlock(h)
    return h


def _open_clipboard(retries: int = 20) -> bool:
    for _ in range(retries):
        if user32.OpenClipboard(None):
            return True
        time.sleep(0.02)
    return False


def copy_rgb_to_clipboard(rgb: bytes, w: int, h: int, png: bytes | None = None) -> bool:
    """把图片写入剪贴板：同时提供 CF_DIB（32 位，兼容大多数程序）和注册格式 "PNG"。"""
    if not _open_clipboard():
        logging.warning("剪贴板被占用，复制失败")
        return False
    try:
        user32.EmptyClipboard()
        # 32 位 DIB，CF_DIB 要求自下而上存储，alpha 全部填 0xFF 避免被视为透明
        bgra = bytearray(w * h * 4)
        bgra[0::4] = rgb[2::3]
        bgra[1::4] = rgb[1::3]
        bgra[2::4] = rgb[0::3]
        bgra[3::4] = b"\xff" * (w * h)
        stride = w * 4
        rows = b"".join(bytes(bgra[(h - 1 - i) * stride:(h - i) * stride]) for i in range(h))
        header = struct.pack("<IiiHHIIiiII", 40, w, h, 1, 32, 0, len(rows), 0, 0, 0, 0)
        user32.SetClipboardData(CF_DIB, _alloc_global(header + rows))
        if png:
            fmt = user32.RegisterClipboardFormatW("PNG")
            if fmt:
                user32.SetClipboardData(fmt, _alloc_global(png))
        return True
    finally:
        user32.CloseClipboard()


def copy_text_to_clipboard(text: str) -> bool:
    data = text.encode("utf-16-le") + b"\x00\x00"
    if not _open_clipboard():
        return False
    try:
        user32.EmptyClipboard()
        user32.SetClipboardData(CF_UNICODETEXT, _alloc_global(data))
        return True
    finally:
        user32.CloseClipboard()


def copy_files_to_clipboard(paths: list[str]) -> bool:
    """把文件/文件夹本体写入剪贴板（CF_HDROP），可在资源管理器里直接 Ctrl+V。"""
    if not paths:
        return False
    if not _open_clipboard():
        return False
    try:
        user32.EmptyClipboard()
        user32.SetClipboardData(CF_HDROP, _alloc_global(build_dropfiles(paths)))
        return True
    finally:
        user32.CloseClipboard()


# ==========================================================================
# 轻量提示条（toast）
# ==========================================================================
def toast(app: "App", text: str, x: int, y: int, ms: int = 1600) -> None:
    """屏幕提示条。先 withdraw 完成布局再定位、最后 deiconify：
    否则同进程已有置顶无边框窗口时，Tk 会忽略首次 geometry 请求，窗口落到 (0,0)。"""
    try:
        x0, y0, vw, vh = virtual_screen()
        t = tk.Toplevel(app.root)
        t.withdraw()
        t.overrideredirect(True)
        t.attributes("-topmost", True)
        t.configure(bg="#0f172a")
        tk.Label(
            t, text=text, bg="#0f172a", fg="#ffffff",
            font=("Microsoft YaHei UI", 9), padx=10, pady=5,
        ).pack(padx=1, pady=1)
        t.update_idletasks()
        tw, th = t.winfo_reqwidth(), t.winfo_reqheight()
        tx = max(x0, min(x, x0 + vw - tw - 4))
        ty = max(y0, min(y, y0 + vh - th - 4))
        t.geometry(f"+{tx}+{ty}")
        t.deiconify()
        t.lift()

        def _close():
            try:
                t.destroy()
            except tk.TclError:
                pass

        app.root.after(ms, _close)
    except tk.TclError:
        pass


# ==========================================================================
# 全局热键线程 / 命名事件监听线程
# ==========================================================================
def hotkey_text(mods: int, vk: int) -> str:
    """把修饰键和虚拟键码格式化成 'Ctrl+Alt+S' 这样的可读文本。"""
    parts = []
    if mods & MOD_CONTROL:
        parts.append("Ctrl")
    if mods & MOD_ALT:
        parts.append("Alt")
    if mods & MOD_SHIFT:
        parts.append("Shift")
    if 0x70 <= vk <= 0x87:
        parts.append(f"F{vk - 0x6F}")
    elif 0x30 <= vk <= 0x5A:
        parts.append(chr(vk))
    else:
        parts.append(f"VK_{vk}")
    return "+".join(parts)


HOTKEY_DEFAULT_TEXT = {
    hid: (hotkey_text(prefs[0][0], prefs[0][1]) if prefs else "")
    for hid, prefs in HOTKEY_PREFS
}


def parse_hotkey_text(text: str) -> tuple[int, int] | None:
    """解析 'F1' / 'Ctrl+Alt+S' 这样的热键文本，返回 (mods, vk)（不含 MOD_NOREPEAT）。"""
    if not text or not isinstance(text, str):
        return None
    parts = [p.strip() for p in text.split("+") if p.strip()]
    if not parts:
        return None
    mods = 0
    vk = None
    for part in parts:
        low = part.lower()
        if low in ("ctrl", "control"):
            mods |= MOD_CONTROL
        elif low in ("alt", "menu"):
            mods |= MOD_ALT
        elif low == "shift":
            mods |= MOD_SHIFT
        else:
            if vk is not None:
                return None
            p = part.upper()
            if re.fullmatch(r"F([1-9]|1[0-9]|2[0-4])", p):
                vk = 0x6F + int(p[1:])
            elif re.fullmatch(r"[A-Z0-9]", p):
                vk = ord(p)
            else:
                return None
    if vk is None:
        return None
    # 非功能键必须搭配修饰键，避免抢占普通打字按键
    if not (0x70 <= vk <= 0x87) and mods == 0:
        return None
    return mods, vk


def load_settings() -> dict:
    data = dict(DEFAULT_SETTINGS)
    try:
        raw = json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            for k, v in raw.items():
                if k not in DEFAULT_SETTINGS:
                    continue
                if k.startswith("hotkey_"):
                    if isinstance(v, str) and parse_hotkey_text(v):
                        data[k] = v.strip()
                elif isinstance(v, bool):
                    data[k] = v
    except (OSError, ValueError):
        pass
    return data


def save_settings(settings: dict) -> bool:
    try:
        SETTINGS_PATH.parent.mkdir(parents=True, exist_ok=True)
        SETTINGS_PATH.write_text(
            json.dumps(settings, ensure_ascii=False, indent=2), encoding="utf-8")
        return True
    except OSError:
        logging.exception("保存设置失败")
        return False


def build_hotkey_prefs(settings: dict) -> list[tuple[int, list[tuple[int, int]]]]:
    """根据设置生成热键注册候选表：首选自定义键，失败后按默认候选降级。"""
    def make_prefs(default_idx: int, key_name: str):
        defaults = list(HOTKEY_PREFS[default_idx][1])
        parsed = parse_hotkey_text(settings.get(key_name, ""))
        prefs = []
        if parsed:
            prefs.append((parsed[0] | MOD_NOREPEAT, parsed[1]))
        seen = set(prefs)
        for m, v in defaults:
            if (m, v) not in seen:
                prefs.append((m, v))
                seen.add((m, v))
        return prefs

    return [
        (HK_SHOT_ID, make_prefs(0, "hotkey_shot")),
        (HK_FIND_ID, []),
        (HK_REC_ID, make_prefs(2, "hotkey_rec")),
    ]


class HotkeyThread(threading.Thread):
    """独立线程注册全局热键并跑 GetMessage 消息循环，按下后把热键 id 放进队列。
    同一消息循环里安装 WH_KEYBOARD_LL 低级键盘钩子，识别“双击 Ctrl”呼出搜索面板。"""

    def __init__(self, q: "queue.Queue", prefs: list | None = None):
        super().__init__(daemon=True, name="hotkey-thread")
        self.q = q
        self.prefs = prefs if prefs is not None else HOTKEY_PREFS
        self.names: dict[int, str] = {}   # 实际注册成功的热键文本
        self.failed: list[int] = []
        self.double_ctrl_ok = False
        self._last_ctrl_up = 0.0
        self._hook = None
        self._hook_proc = None            # 持有回调对象引用，防止被垃圾回收
        self._tid: int | None = None
        self._registered: list[int] = []

    def _hook_cb(self, n_code, w_param, l_param):
        if n_code == 0:
            try:
                kb = ctypes.cast(l_param, ctypes.POINTER(KBDLLHOOKSTRUCT)).contents
                vk = kb.vkCode
                if w_param in (WM_KEYUP, WM_SYSKEYUP):
                    if vk in (VK_CONTROL, VK_LCONTROL, VK_RCONTROL):
                        now = time.monotonic()
                        if now - self._last_ctrl_up <= DOUBLE_CTRL_INTERVAL:
                            self._last_ctrl_up = 0.0
                            self.q.put(HK_FIND_ID)
                        else:
                            self._last_ctrl_up = now
                    else:
                        self._last_ctrl_up = 0.0
                elif w_param in (WM_KEYDOWN, WM_SYSKEYDOWN) and \
                        vk not in (VK_CONTROL, VK_LCONTROL, VK_RCONTROL):
                    self._last_ctrl_up = 0.0
            except Exception:
                pass
        return user32.CallNextHookEx(None, n_code, w_param, l_param)

    def _install_double_ctrl_hook(self) -> None:
        try:
            self._hook_proc = HOOKPROC(self._hook_cb)
            self._hook = user32.SetWindowsHookExW(WH_KEYBOARD_LL, self._hook_proc, None, 0)
        except Exception:
            logging.exception("安装双击 Ctrl 钩子异常")
            self._hook = None
        if self._hook:
            self.double_ctrl_ok = True
            logging.info("双击 Ctrl 钩子安装成功")
        else:
            logging.warning("双击 Ctrl 钩子安装失败 err=%s", ctypes.get_last_error())

    def run(self) -> None:
        msg = wt.MSG()
        self._tid = kernel32.GetCurrentThreadId()
        # 先取一次消息，确保线程消息队列已经建立，RegisterHotKey 才能投递 WM_HOTKEY
        user32.PeekMessageW(ctypes.byref(msg), None, 0, 0, 0)
        for hid, prefs in self.prefs:
            if not prefs:
                continue    # 该动作不注册全局组合键（如搜索面板由双击 Ctrl 触发）
            for mods, vk in prefs:
                if user32.RegisterHotKey(None, hid, mods, vk):
                    self.names[hid] = hotkey_text(mods, vk)
                    self._registered.append(hid)
                    logging.info("热键注册成功 %s = %s", hid, self.names[hid])
                    break
                logging.warning(
                    "RegisterHotKey 失败 id=%s %s err=%s",
                    hid, hotkey_text(mods, vk), ctypes.get_last_error(),
                )
            else:
                self.failed.append(hid)
        self._install_double_ctrl_hook()
        while True:
            r = user32.GetMessageW(ctypes.byref(msg), None, 0, 0)
            if r == 0 or r == -1:
                break
            if msg.message == WM_HOTKEY:
                self.q.put(int(msg.wParam))
        for hid in self._registered:
            try:
                user32.UnregisterHotKey(None, hid)
            except Exception:
                pass
        self._registered.clear()
        if self._hook:
            user32.UnhookWindowsHookEx(self._hook)
            self._hook = None

    def stop(self):
        self._tid = getattr(self, "_tid", None)
        if self._tid:
            try:
                user32.PostThreadMessageW(self._tid, WM_QUIT, 0, 0)
            except Exception:
                pass


class EventWatcher(threading.Thread):
    """监听两个命名事件（Shot / Quit），把对应动作 id 放进队列。"""

    def __init__(self, q: "queue.Queue"):
        super().__init__(daemon=True, name="event-watcher")
        self.q = q

    def run(self) -> None:
        handles = [kernel32.CreateEventW(None, False, False, name) for name, _ in EVENT_IDS]
        arr = (c_void * len(handles))(*handles)
        while True:
            r = kernel32.WaitForMultipleObjects(len(handles), arr, False, 0xFFFFFFFF)
            if r < len(handles):
                self.q.put(EVENT_IDS[r][1])
            else:
                time.sleep(0.05)


def signal_event(name: str) -> None:
    h = kernel32.CreateEventW(None, False, False, name)
    if h:
        kernel32.SetEvent(h)
        kernel32.CloseHandle(h)


def _write_tray_ico(path: Path) -> None:
    """生成 32×32 蓝底白 S 的托盘图标（ICO，纯 Python 拼装，不依赖外部资源）。"""
    size = 32
    bg = (0xEB, 0x63, 0x25, 0xFF)      # BGRA：#2563EB
    fg = (0xFF, 0xFF, 0xFF, 0xFF)
    clear = (0x00, 0x00, 0x00, 0x00)
    glyph = ["01111", "10000", "10000", "01110", "00001", "00001", "11110"]
    scale = 4
    gx0 = (size - 5 * scale) // 2
    gy0 = (size - 7 * scale) // 2
    px = [[bg] * size for _ in range(size)]
    # 四角切 2px，形成轻微圆角
    for cy in (0, 1, size - 2, size - 1):
        for cx in (0, 1, size - 2, size - 1):
            if (cy in (0, size - 1)) or (cx in (0, size - 1)):
                px[cy][cx] = clear
    for gy, row in enumerate(glyph):
        for gx, ch in enumerate(row):
            if ch == "1":
                for dy in range(scale):
                    for dx in range(scale):
                        px[gy0 + gy * scale + dy][gx0 + gx * scale + dx] = fg
    xor = bytearray()
    for y in range(size - 1, -1, -1):     # DIB 自下而上
        for x in range(size):
            xor += bytes(px[y][x])
    and_mask = bytes(size * 4)             # 32 位/行 → 每行 4 字节，全部 0（由 alpha 决定透明）
    bih = struct.pack("<IiiHHIIiiII", 40, size, size * 2, 1, 32, 0,
                      len(xor) + len(and_mask), 0, 0, 0, 0)
    img = bih + bytes(xor) + and_mask
    ico = struct.pack("<HHH", 0, 1, 1) + struct.pack(
        "<BBBBHHII", size, size, 0, 0, 1, 32, len(img), 22) + img
    path.write_bytes(ico)


AUTOSTART_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
AUTOSTART_NAME = APP_NAME


def _autostart_command() -> str:
    """开机自启动写入注册表的命令行：exe 版直接启动自身；源码版用 pythonw 启动脚本。"""
    if getattr(sys, "frozen", False):
        return f'"{sys.executable}"'
    exe = Path(sys.executable)
    pyw = exe.with_name("pythonw.exe")
    runner = pyw if pyw.exists() else exe
    return f'"{runner}" "{Path(__file__).resolve()}"'


def autostart_enabled() -> bool:
    """当前用户注册表 Run 项里是否已登记本程序的启动项（且路径与当前运行方式一致）。"""
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, AUTOSTART_KEY, 0, winreg.KEY_READ) as k:
            val, _ = winreg.QueryValueEx(k, AUTOSTART_NAME)
            return str(val).strip().lower() == _autostart_command().lower()
    except OSError:
        return False


def set_autostart(enabled: bool) -> bool:
    """开启/关闭当前用户的开机自启动（HKCU\\...\\Run，无需管理员权限）。"""
    try:
        with winreg.CreateKeyEx(
                winreg.HKEY_CURRENT_USER, AUTOSTART_KEY, 0, winreg.KEY_SET_VALUE) as k:
            if enabled:
                winreg.SetValueEx(k, AUTOSTART_NAME, 0, winreg.REG_SZ, _autostart_command())
            else:
                try:
                    winreg.DeleteValue(k, AUTOSTART_NAME)
                except FileNotFoundError:
                    pass
        logging.info("开机自启动已%s（%s）",
                     "开启" if enabled else "关闭", _autostart_command())
        return True
    except OSError:
        logging.exception("设置开机自启动失败")
        return False


class TrayIcon(threading.Thread):
    """系统托盘图标线程（右下角通知区域）。
    左键单击：呼出/收起搜索面板；右键菜单：打开搜索面板 / 立即截图 / 开始录屏 / 设置 / 开机自启动 / 退出。
    动作通过 queue 投递给 Tk 主循环，本线程不直接操作 Tk。"""
    MENU_FIND = 1
    MENU_SHOT = 2
    MENU_QUIT = 3
    MENU_AUTOSTART = 4
    MENU_REC = 5
    MENU_SETTINGS = 6

    def __init__(self, q: "queue.Queue", hotkey_labels: dict | None = None):
        super().__init__(daemon=True, name="tray-thread")
        self.q = q
        self.hotkey_labels = hotkey_labels if hotkey_labels is not None else {"shot": "F1", "rec": "F2"}
        self.hwnd = None
        self.hicon = None
        self.ok = False
        self._nid: NOTIFYICONDATAW | None = None
        self._proc = None
        self._taskbar_created_msg = 0

    def run(self) -> None:
        try:
            self._run()
        except Exception:
            logging.exception("托盘线程异常")

    def _run(self) -> None:
        hinst = kernel32.GetModuleHandleW(None)
        self._proc = WNDPROC(self._wndproc)
        wc = WNDCLASSEXW()
        wc.cbSize = ctypes.sizeof(WNDCLASSEXW)
        wc.lpfnWndProc = self._proc
        wc.hInstance = hinst
        wc.lpszClassName = "SnapSeekTrayWnd"
        user32.RegisterClassExW(ctypes.byref(wc))
        self._taskbar_created_msg = user32.RegisterWindowMessageW("TaskbarCreated")
        self.hwnd = user32.CreateWindowExW(
            0, "SnapSeekTrayWnd", APP_NAME, 0, 0, 0, 0, 0, None, None, hinst, None)
        if not self.hwnd:
            logging.warning("创建托盘窗口失败 err=%s", ctypes.get_last_error())
            return
        # 图标：优先自绘 ico，失败退回系统默认应用图标
        him = None
        ico_path = DATA_DIR / "tray.ico"
        try:
            DATA_DIR.mkdir(parents=True, exist_ok=True)
            if not ico_path.exists() or ico_path.stat().st_size < 100:
                _write_tray_ico(ico_path)
            him = user32.LoadImageW(None, str(ico_path), IMAGE_ICON, 32, 32, LR_LOADFROMFILE)
        except OSError:
            him = None
        if not him:
            him = user32.LoadIconW(None, ctypes.c_void_p(IDI_APPLICATION))
        self.hicon = him
        # 首次启动带气泡提示；若开机自启时 Explorer 尚未就绪导致添加失败，交给 WM_TIMER 重试
        self._add_icon(show_balloon=True)

        msg = wt.MSG()
        while True:
            r = user32.GetMessageW(ctypes.byref(msg), None, 0, 0)
            if r == 0 or r == -1:
                break
            user32.TranslateMessage(ctypes.byref(msg))
            user32.DispatchMessageW(ctypes.byref(msg))
        logging.info("托盘线程结束")

    def _add_icon(self, show_balloon: bool = False) -> bool:
        """添加托盘图标；失败时为宿主窗口设置重试定时器，成功则停止重试。"""
        if not self.hwnd:
            return False
        nid = NOTIFYICONDATAW()
        nid.cbSize = ctypes.sizeof(NOTIFYICONDATAW)
        nid.hWnd = self.hwnd
        nid.uID = TRAY_UID
        nid.uCallbackMessage = WM_TRAY_CALLBACK
        nid.hIcon = self.hicon
        shot_hk = self.hotkey_labels.get("shot", "F1")
        rec_hk = self.hotkey_labels.get("rec", "F2")
        nid.szTip = f"SnapSeek · {shot_hk} 截图 / {rec_hk} 录屏 / 双击 Ctrl 搜索"
        flags = NIF_MESSAGE | NIF_ICON | NIF_TIP
        if show_balloon:
            flags |= NIF_INFO
            nid.szInfoTitle = APP_NAME
            nid.szInfo = (f"已最小化到右下角托盘。{shot_hk} 截图，{rec_hk} 录屏，"
                          "双击 Ctrl 搜索；右键托盘图标可设置或退出。")
            nid.dwInfoFlags = NIIF_INFO
        nid.uFlags = flags
        ok = bool(shell32.Shell_NotifyIconW(NIM_ADD, ctypes.byref(nid)))
        if ok:
            self._nid = nid
            self.ok = True
            try:
                user32.KillTimer(self.hwnd, TRAY_RETRY_TIMER_ID)
            except Exception:
                pass
            logging.info("托盘图标已添加（show_balloon=%s）", show_balloon)
            return True
        self._nid = None
        self.ok = False
        logging.warning("托盘图标添加失败 err=%s，%dms 后重试",
                        ctypes.get_last_error(), TRAY_RETRY_MS)
        try:
            user32.SetTimer(self.hwnd, TRAY_RETRY_TIMER_ID, TRAY_RETRY_MS, None)
        except Exception:
            logging.exception("设置托盘图标重试定时器失败")
        return False

    def _wndproc(self, hwnd, msg, wparam, lparam):
        try:
            if self._taskbar_created_msg and msg == self._taskbar_created_msg:
                # Explorer 重启后旧托盘图标注册失效，需要重新添加；失败会进入定时重试
                logging.info("收到 TaskbarCreated，重新添加托盘图标")
                self._nid = None
                self.ok = False
                self._add_icon(show_balloon=False)
                return 0
            if msg == WM_TIMER and int(wparam) == TRAY_RETRY_TIMER_ID:
                self._add_icon(show_balloon=False)
                return 0
            if msg == WM_TRAY_CALLBACK:
                ev = int(lparam) & 0xFFFF
                if ev in (WM_LBUTTONUP, WM_LBUTTONDBLCLK):
                    self.q.put(HK_FIND_ID)
                    return 0
                if ev in (WM_RBUTTONUP, WM_CONTEXTMENU):
                    self._show_menu(hwnd)
                    return 0
            elif msg == WM_CLOSE:
                user32.DestroyWindow(hwnd)
                return 0
            elif msg == WM_DESTROY:
                self._remove_icon()
                try:
                    user32.KillTimer(hwnd, TRAY_RETRY_TIMER_ID)
                except Exception:
                    pass
                user32.PostQuitMessage(0)
                return 0
        except Exception:
            logging.exception("托盘窗口过程异常")
        return user32.DefWindowProcW(hwnd, msg, wparam, lparam)

    def _show_menu(self, hwnd) -> None:
        menu = user32.CreatePopupMenu()
        if not menu:
            return
        shot_hk = self.hotkey_labels.get("shot", "F1")
        rec_hk = self.hotkey_labels.get("rec", "F2")
        user32.AppendMenuW(menu, MF_STRING, self.MENU_FIND, "打开搜索面板（双击 Ctrl）")
        user32.AppendMenuW(menu, MF_STRING, self.MENU_SHOT, f"立即截图（{shot_hk}）")
        user32.AppendMenuW(menu, MF_STRING, self.MENU_REC, f"开始/停止录屏（{rec_hk}）")
        user32.AppendMenuW(menu, MF_STRING, self.MENU_SETTINGS, "设置热键与录屏…")
        auto_on = autostart_enabled()
        user32.AppendMenuW(
            menu, MF_STRING | (MF_CHECKED if auto_on else 0),
            self.MENU_AUTOSTART, "开机自启动")
        user32.AppendMenuW(menu, MF_SEPARATOR, 0, None)
        user32.AppendMenuW(menu, MF_STRING, self.MENU_QUIT, "退出 " + APP_NAME)
        pt = wt.POINT()
        user32.GetCursorPos(ctypes.byref(pt))
        # 菜单弹出前必须把宿主窗口设为前台，否则点菜单外不会自动关闭
        user32.SetForegroundWindow(hwnd)
        cmd = user32.TrackPopupMenu(
            menu, TPM_RIGHTBUTTON | TPM_RETURNCMD | TPM_NONOTIFY,
            pt.x, pt.y, 0, hwnd, None)
        user32.PostMessageW(hwnd, 0, 0, 0)   # WM_NULL，消除菜单残留
        user32.DestroyMenu(menu)
        if cmd == self.MENU_FIND:
            self.q.put(HK_FIND_ID)
        elif cmd == self.MENU_SHOT:
            self.q.put(HK_SHOT_ID)
        elif cmd == self.MENU_REC:
            self.q.put(HK_REC_ID)
        elif cmd == self.MENU_SETTINGS:
            self.q.put(HK_SETTINGS_ID)
        elif cmd == self.MENU_AUTOSTART:
            # 勾选状态即时切换（下次打开菜单按注册表实际状态显示）
            set_autostart(not autostart_enabled())
        elif cmd == self.MENU_QUIT:
            logging.info("托盘菜单退出")
            self.q.put(103)

    def _remove_icon(self) -> None:
        if self._nid is not None:
            try:
                shell32.Shell_NotifyIconW(NIM_DELETE, ctypes.byref(self._nid))
            except Exception:
                pass
            self._nid = None

    def stop(self) -> None:
        """退出时移除托盘图标并结束消息循环。"""
        if self.hwnd:
            user32.PostMessageW(self.hwnd, WM_CLOSE, 0, 0)


def acquire_single_instance():
    """获取单实例互斥体；已有实例在运行时返回 None。"""
    h = kernel32.CreateMutexW(None, False, MUTEX_NAME)
    if ctypes.get_last_error() == ERROR_ALREADY_EXISTS:
        return None
    return h


# ==========================================================================
# 文件索引（SQLite + 目录 mtime 增量）
# ==========================================================================
def _escape_like(s: str) -> str:
    """转义 LIKE 通配符，配合 ESCAPE '\\' 使用。"""
    return s.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


def _skip_dir(name: str) -> bool:
    low = name.lower()
    return low in SKIP_DIR_NAMES or name.startswith(".") or name.startswith("$")


FILE_ATTRIBUTE_REPARSE_POINT = 0x0400


def _entry_kind(e: os.DirEntry):
    """判定目录项类型，返回 ('dir' | 'file' | None, stat_result)。

    符号链接、目录 junction 等重解析点一律跳过：否则会顺着
    'Local Settings' / 'Application Data' 这类 junction 绕回 AppData，
    造成重复索引甚至环路。
    """
    try:
        st = e.stat(follow_symlinks=False)
    except OSError:
        return None, None
    if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
        return None, None
    if stat.S_ISDIR(st.st_mode):
        return "dir", st
    if stat.S_ISREG(st.st_mode):
        return "file", st
    return None, None


class MONITORINFO(ctypes.Structure):
    _fields_ = [
        ("cbSize", wt.DWORD),
        ("rcMonitor", wt.RECT),
        ("rcWork", wt.RECT),
        ("dwFlags", wt.DWORD),
    ]


MONITOR_DEFAULTTONEAREST = 2


def monitor_work_area_at(x: int, y: int) -> tuple[int, int, int, int]:
    """返回坐标所在显示器的工作区 (left, top, right, bottom)，不含任务栏；失败时退回虚拟屏幕。"""
    try:
        pt = wt.POINT(int(x), int(y))
        hmon = user32.MonitorFromPoint(pt, MONITOR_DEFAULTTONEAREST)
        if hmon:
            mi = MONITORINFO()
            mi.cbSize = ctypes.sizeof(MONITORINFO)
            if user32.GetMonitorInfoW(hmon, ctypes.byref(mi)):
                r = mi.rcWork
                return int(r.left), int(r.top), int(r.right), int(r.bottom)
    except Exception:
        pass
    vx, vy, vw, vh = virtual_screen()
    return vx, vy, vx + vw, vy + vh


def default_roots() -> list[str]:
    """所有本地固定磁盘的根目录。"""
    roots = []
    mask = kernel32.GetLogicalDrives()
    for i in range(26):
        if mask & (1 << i):
            d = f"{chr(65 + i)}:\\"
            if kernel32.GetDriveTypeW(d) == 3:  # DRIVE_FIXED
                roots.append(d)
    return roots


class _DirChangeWatcher:
    """基于 ReadDirectoryChangesW 的目录变化监听器。

    每个固定磁盘根目录一个后台线程，阻塞等待系统通知；收到通知后只把
    变化的父目录/被删除路径批量交给回调，不在监听线程里访问数据库。
    """

    BUFFER_SIZE = 256 * 1024

    def __init__(self, roots: list[str], on_batch, on_problem):
        self.roots = list(roots)
        self._on_batch = on_batch
        self._on_problem = on_problem
        self._stop = threading.Event()
        self._handles: set[int] = set()
        self._handles_lock = threading.Lock()
        self._threads: list[threading.Thread] = []

    def start(self) -> None:
        for root in self.roots:
            t = threading.Thread(
                target=self._reader, args=(root,), daemon=True,
                name=f"dir-watch-{root[:1]}",
            )
            self._threads.append(t)
            t.start()

    def stop(self) -> None:
        self._stop.set()
        with self._handles_lock:
            handles = list(self._handles)
        for h in handles:
            try:
                kernel32.CancelIoEx(h, None)
            except Exception:
                pass
        for t in self._threads:
            t.join(timeout=1.0)

    def _reader(self, root: str) -> None:
        invalid = ctypes.c_void_p(-1).value
        handle = kernel32.CreateFileW(
            root,
            FILE_LIST_DIRECTORY,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            None,
            OPEN_EXISTING,
            FILE_FLAG_BACKUP_SEMANTICS,
            None,
        )
        if not handle or handle == invalid:
            err = ctypes.get_last_error()
            logging.warning("目录监听打开失败 root=%s err=%s", root, err)
            self._on_problem("failed", root)
            return
        with self._handles_lock:
            self._handles.add(handle)
        buf = ctypes.create_string_buffer(self.BUFFER_SIZE)
        try:
            while not self._stop.is_set():
                returned = wt.DWORD(0)
                ok = kernel32.ReadDirectoryChangesW(
                    handle,
                    buf,
                    self.BUFFER_SIZE,
                    True,
                    FILE_NOTIFY_CHANGE_FILE_NAME | FILE_NOTIFY_CHANGE_DIR_NAME,
                    ctypes.byref(returned),
                    None,
                    None,
                )
                if self._stop.is_set():
                    break
                if not ok:
                    err = ctypes.get_last_error()
                    if err == ERROR_OPERATION_ABORTED:
                        break
                    if err == ERROR_NOTIFY_ENUM_DIR:
                        # 缓冲区溢出：部分事件丢失，交给上层做一次低频兜底校准
                        logging.warning("目录监听缓冲区溢出 root=%s", root)
                        self._on_problem("overflow", root)
                        continue
                    logging.warning("目录监听失败 root=%s err=%s", root, err)
                    self._on_problem("failed", root)
                    break
                n = returned.value
                if n <= 0:
                    break
                self._dispatch_buffer(root, buf.raw[:n])
        except Exception:
            logging.exception("目录监听线程异常 root=%s", root)
            self._on_problem("failed", root)
        finally:
            with self._handles_lock:
                self._handles.discard(handle)
            kernel32.CloseHandle(handle)

    def _dispatch_buffer(self, root: str, data: bytes) -> None:
        dirs: set[str] = set()
        purges: set[str] = set()
        off = 0
        n = len(data)
        while off + 12 <= n:
            nxt, action, flen = struct.unpack_from("<III", data, off)
            if flen <= 0 or off + 12 + flen > n:
                break
            rel = data[off + 12:off + 12 + flen].decode("utf-16-le", "ignore")
            if rel:
                self._handle_event(root, rel, action, dirs, purges)
            if nxt == 0:
                break
            off += nxt
            if off <= 0 or off >= n:
                break
        if dirs or purges:
            self._on_batch(dirs, purges)

    @staticmethod
    def _handle_event(root: str, rel: str, action: int,
                      dirs: set[str], purges: set[str]) -> None:
        rel = rel.lstrip("\\")
        if not rel:
            return
        parts = rel.split("\\")
        # 只检查父路径中的目录名；文件名即便以 . 开头也不是跳过目录
        for part in parts[:-1]:
            if not part or _skip_dir(part):
                return
        full = os.path.normpath(os.path.join(root, rel))
        parent = os.path.dirname(full) or root
        if action in (FILE_ACTION_ADDED, FILE_ACTION_MODIFIED,
                      FILE_ACTION_RENAMED_NEW_NAME):
            dirs.add(parent)
        elif action in (FILE_ACTION_REMOVED, FILE_ACTION_RENAMED_OLD_NAME):
            purges.add(full)
            dirs.add(parent)


class Indexer:
    """后台索引线程：首次全量扫描；之后按目录 mtime_ns 做增量更新。
    程序运行期间由 ReadDirectoryChangesW 监听变化，只重扫变化的父目录。"""

    WATCH_QUIET = 0.05      # 单次文件变化后的防抖窗口
    WATCH_MAX_BATCH = 0.5   # 连续大量变化时最长合并时间
    SCHEMA_VERSION = 2
    # v2：不再单独存 path 列（由 parent + '\' + name 拼接），行更窄、扫描更快
    SCHEMA = (
        "CREATE TABLE IF NOT EXISTS files("
        " id INTEGER PRIMARY KEY,"
        " parent TEXT NOT NULL,"
        " name TEXT NOT NULL,"
        " name_lower TEXT NOT NULL,"
        " is_dir INTEGER NOT NULL,"
        " size INTEGER,"
        " mtime INTEGER);"
        "CREATE INDEX IF NOT EXISTS idx_files_parent ON files(parent);"
        "CREATE INDEX IF NOT EXISTS idx_files_name_lower ON files(name_lower);"
        "CREATE TABLE IF NOT EXISTS dirs(path TEXT PRIMARY KEY, mtime INTEGER);"
        "CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);"
    )

    def __init__(self, db_path, roots: list[str] | None = None):
        self.db_path = str(db_path)
        self.roots = roots  # None 表示使用 default_roots()
        self.state = {"phase": "idle", "count": 0}
        self._lock = threading.Lock()
        self._watch_lock = threading.Lock()
        self._stop = threading.Event()
        self._schema_ready = threading.Event()
        self._watch_queue: "queue.Queue" = queue.Queue()
        self._watcher: _DirChangeWatcher | None = None
        self._change_thread: threading.Thread | None = None
        self._watcher_failed = False
        self._last_fallback = 0.0
        self._fallback_pending = False
        self.generation = 0

    def start(self, full: bool = False) -> bool:
        """在后台线程启动一次扫描，并确保目录监听已启动。返回是否成功抢到扫描锁。"""
        self._ensure_watching()
        if not self._lock.acquire(blocking=False):
            logging.info("索引线程正忙，忽略本次请求")
            return False
        try:
            t = threading.Thread(target=self._worker, args=(full, True),
                                 daemon=True, name="indexer")
            t.start()
        except Exception:
            self._lock.release()
            raise
        return True

    def stop(self) -> None:
        """停止目录监听与后台更新线程（程序退出时调用）。"""
        self._stop.set()
        with self._watch_lock:
            watcher = self._watcher
            worker = self._change_thread
            self._watcher = None
            self._change_thread = None
        if watcher is not None:
            try:
                watcher.stop()
            except Exception:
                logging.exception("停止目录监听失败")
        if worker is not None and worker.is_alive():
            worker.join(timeout=1.0)

    def _ensure_watching(self) -> None:
        with self._watch_lock:
            if self._watcher is None and not self._stop.is_set():
                roots = list(self.roots) if self.roots is not None else default_roots()
                if roots:
                    self._watcher = _DirChangeWatcher(
                        roots, self._on_watch_batch, self._on_watch_problem,
                    )
                    self._watcher.start()
            if (self._change_thread is None
                    and self._watcher is not None
                    and not self._stop.is_set()):
                self._change_thread = threading.Thread(
                    target=self._change_loop, daemon=True, name="index-watch-apply",
                )
                self._change_thread.start()

    def _on_watch_batch(self, dirs: set[str], purges: set[str]) -> None:
        if not self._stop.is_set():
            self._watch_queue.put(("changes", dirs, purges))

    def _on_watch_problem(self, kind: str, root: str) -> None:
        if not self._stop.is_set():
            self._watch_queue.put((kind, root))

    def _change_loop(self) -> None:
        """合并目录监听事件，短暂防抖后批量更新受影响目录。"""
        # 等首次建库/结构校验完成，避免监听线程抢在 schema 创建前写库
        while not self._stop.is_set() and not self._schema_ready.is_set():
            self._schema_ready.wait(0.2)
        if self._stop.is_set():
            return
        while not self._stop.is_set():
            try:
                item = self._watch_queue.get(timeout=0.5)
            except queue.Empty:
                self._maybe_fallback_scan()
                continue
            if self._stop.is_set():
                break
            dirs: set[str] = set()
            purges: set[str] = set()
            need_fallback = False
            handled = False
            deadline = time.monotonic() + self.WATCH_MAX_BATCH
            while True:
                kind = item[0]
                if kind == "changes":
                    dirs.update(item[1])
                    purges.update(item[2])
                    handled = True
                elif kind == "overflow":
                    need_fallback = True
                elif kind == "failed":
                    self._watcher_failed = True
                    logging.warning("目录监听不可用，启用低频兜底扫描 root=%s", item[1])
                # 安静 50ms 即提交单个变化；连续大量事件时合并到最长 0.5s
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                try:
                    item = self._watch_queue.get(timeout=min(self.WATCH_QUIET, remaining))
                except queue.Empty:
                    break
            if self._stop.is_set():
                break
            if handled and (dirs or purges):
                self._apply_watch_batch(dirs, purges)
            if need_fallback:
                self._maybe_fallback_scan(force=True)
            self._maybe_fallback_scan()

    def _maybe_fallback_scan(self, force: bool = False) -> None:
        """监听失败时每 60s 兜底一次全量增量扫描；缓冲区溢出时立即校准（限频）。
        如果此时扫描线程正忙，保留 _fallback_pending，等线程空闲后继续重试，避免校准丢失。"""
        now = time.time()
        if not force and not self._watcher_failed and not self._fallback_pending:
            return
        urgent = force or self._fallback_pending
        interval = 10.0 if urgent else 60.0
        if now - self._last_fallback < interval:
            return
        self._last_fallback = now
        if force:
            self._fallback_pending = True
        logging.info("触发索引兜底扫描 watcher_failed=%s force=%s pending=%s",
                     self._watcher_failed, force, self._fallback_pending)
        try:
            started = self.start()
        except Exception:
            logging.exception("启动兜底扫描失败")
            started = False
        if started:
            self._fallback_pending = False
        else:
            logging.info("索引线程正忙，兜底扫描保留待重试")

    def _purge_subtree(self, conn: sqlite3.Connection, path: str) -> int:
        """删除某个已删除/重命名旧路径对应的目录与文件记录（含整个子树）。"""
        path = path.rstrip("\\")
        if not path or len(path) <= 2:
            return 0
        pattern = _escape_like(path + "\\") + "%"
        cur = conn.execute(
            "DELETE FROM files WHERE parent=? OR parent LIKE ? ESCAPE '\\'",
            (path, pattern),
        )
        deleted = cur.rowcount if cur.rowcount and cur.rowcount > 0 else 0
        conn.execute(
            "DELETE FROM dirs WHERE path=? OR path LIKE ? ESCAPE '\\'",
            (path, pattern),
        )
        return deleted

    def _apply_watch_batch(self, dirs: set[str], purges: set[str]) -> None:
        """后台把监听事件合并后写入 SQLite；只重扫受影响的目录。"""
        if self._stop.is_set():
            return
        t0 = time.time()
        conn = None
        try:
            # 等首次全量扫描释放写锁；平时这里几乎立即拿到
            self._lock.acquire()
            try:
                conn = sqlite3.connect(self.db_path, timeout=15)
                conn.execute("PRAGMA synchronous=NORMAL")
                changed = self._apply_watch_changes(conn, dirs, purges)
                conn.commit()
                if changed:
                    self.generation += 1
                    logging.info(
                        "目录监听增量更新 dirs=%d purge=%d 变更=%d 耗时=%.3fs",
                        len(dirs), len(purges), changed, time.time() - t0,
                    )
            finally:
                self._lock.release()
        except Exception:
            logging.exception("目录监听增量更新失败")
        finally:
            if conn is not None:
                try:
                    conn.close()
                except sqlite3.Error:
                    pass

    def _apply_watch_changes(self, conn: sqlite3.Connection,
                             dirs: set[str], purges: set[str]) -> int:
        changed_rows = 0
        for path in purges:
            changed_rows += self._purge_subtree(conn, path)
        if not dirs:
            return changed_rows
        # 直接事件目录强制重扫；扫描子目录时再根据 dirs.mtime 决定是否继续下钻
        stack: list[tuple[str, int, bool]] = []
        seen_direct: set[str] = set()
        for d in dirs:
            d = d.rstrip("\\") if len(d) > 3 else d
            if not d or d in seen_direct:
                continue
            seen_direct.add(d)
            try:
                st = os.stat(d, follow_symlinks=False)
                if not stat.S_ISDIR(st.st_mode):
                    continue
                if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                    continue
            except OSError:
                continue
            stack.append((d, st.st_mtime_ns, True))

        insert_sql = (
            "INSERT INTO files(parent, name, name_lower, is_dir, size, mtime)"
            " VALUES (?,?,?,?,?,?)"
        )
        visited: set[str] = set()
        last_commit = time.time()
        pending = False
        while stack:
            d, dm, forced = stack.pop()
            if d in visited:
                continue
            visited.add(d)
            try:
                old = conn.execute("SELECT mtime FROM dirs WHERE path=?", (d,)).fetchone()
                old_m = old[0] if old else None
                if not forced and old_m == dm:
                    continue
                # 先记下旧一级子目录，处理子目录被删除但漏事件的情况
                old_child_dirs = [
                    row[0] for row in conn.execute(
                        "SELECT name FROM files WHERE parent=? AND is_dir=1", (d,)
                    )
                ]
                with os.scandir(d) as it:
                    entries = list(it)
            except OSError:
                continue
            conn.execute("DELETE FROM files WHERE parent=?", (d,))
            rows = []
            append_row = rows.append
            new_child_dirs: set[str] = set()
            for e in entries:
                name = e.name
                try:
                    if e.is_dir(follow_symlinks=False):
                        if _skip_dir(name):
                            continue
                        st = e.stat(follow_symlinks=False)
                        if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                            continue
                        append_row((d, name, name.lower(), 1, 0, 0))
                        new_child_dirs.add(name)
                        stack.append((e.path, st.st_mtime_ns, False))
                    elif e.is_file(follow_symlinks=False):
                        st = e.stat(follow_symlinks=False)
                        if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                            continue
                        append_row((d, name, name.lower(), 0, st.st_size, st.st_mtime_ns))
                except OSError:
                    continue
            if rows:
                conn.executemany(insert_sql, rows)
            conn.execute("INSERT OR REPLACE INTO dirs(path, mtime) VALUES (?, ?)", (d, dm))
            changed_rows += len(rows)
            pending = True
            for old_name in old_child_dirs:
                if old_name not in new_child_dirs:
                    old_path = os.path.join(d, old_name)
                    changed_rows += self._purge_subtree(conn, old_path)
            now = time.time()
            if now - last_commit > 0.2:
                conn.commit()
                last_commit = now
                pending = False
        if pending:
            conn.commit()
        return changed_rows

    def _worker(self, full: bool, lock_held: bool = False) -> None:
        if not lock_held and not self._lock.acquire(blocking=False):
            logging.info("索引线程正忙，忽略本次请求")
            return
        conn = None
        try:
            Path(self.db_path).parent.mkdir(parents=True, exist_ok=True)
            conn = sqlite3.connect(self.db_path, timeout=15)
            conn.execute("PRAGMA journal_mode=WAL")
            conn.execute("PRAGMA synchronous=NORMAL")
            ver = conn.execute("PRAGMA user_version").fetchone()[0]
            if ver != self.SCHEMA_VERSION:
                # 旧库结构不兼容：清表重建，并用 VACUUM 把旧文件占用的空间还给磁盘
                logging.info("索引结构升级 %s -> %s，重建数据库", ver, self.SCHEMA_VERSION)
                conn.executescript("DROP TABLE IF EXISTS files; DROP TABLE IF EXISTS dirs; DROP TABLE IF EXISTS meta;")
                conn.execute(f"PRAGMA user_version={self.SCHEMA_VERSION}")
                conn.executescript(self.SCHEMA)
                try:
                    conn.execute("VACUUM")
                except sqlite3.Error:
                    logging.exception("VACUUM 失败")
                full = True
            else:
                conn.executescript(self.SCHEMA)
            self._schema_ready.set()
            if full:
                conn.execute("DELETE FROM files")
                conn.execute("DELETE FROM dirs")
                conn.commit()
            existing = conn.execute("SELECT COUNT(*) FROM files").fetchone()[0]
            is_full = full or existing == 0
            self.state.update(phase="full" if is_full else "incr", count=existing)
            t0 = time.time()
            self._scan(conn, is_full)
            conn.execute("INSERT OR REPLACE INTO meta(k, v) VALUES('last_scan', ?)", (str(int(time.time())),))
            conn.commit()
            self.generation += 1
            self.state.update(phase="done", count=conn.execute("SELECT COUNT(*) FROM files").fetchone()[0])
            logging.info("索引完成 full=%s 条目=%s 耗时=%.2fs", is_full, self.state["count"], time.time() - t0)
        except Exception:
            logging.exception("索引失败")
            self.state.update(phase="error")
        finally:
            if conn is not None:
                conn.close()
            self._lock.release()

    def _scan(self, conn: sqlite3.Connection, full: bool) -> None:
        roots = list(self.roots) if self.roots is not None else default_roots()
        # 栈元素为 (目录路径, 目录 mtime_ns)：子目录的 mtime 直接取自父目录 scandir 条目
        # 缓存的 stat 信息（Windows 上不额外发系统调用），免去每个目录一次 os.stat
        stack: list[tuple[str, int]] = []
        for r in roots:
            try:
                stack.append((r, os.stat(r).st_mtime_ns))
            except OSError:
                continue
        visited: set[str] = set()
        changed_count = 0
        last_tick = 0.0
        last_commit = time.time()
        pending_writes = 0
        est_count = self.state.get("count", 0)
        insert_sql = (
            "INSERT INTO files(parent, name, name_lower, is_dir, size, mtime) VALUES (?,?,?,?,?,?)"
        )
        # 增量扫描先把目录 mtime 一次性读进字典，避免对 5 万多个目录逐个发 SQL 查询
        dir_mtimes = None if full else dict(conn.execute("SELECT path, mtime FROM dirs"))

        while stack:
            d, dm = stack.pop()
            if d in visited:
                continue
            visited.add(d)
            try:
                with os.scandir(d) as it:
                    entries = list(it)
            except OSError:
                continue

            old_mtime = None if dir_mtimes is None else dir_mtimes.get(d)
            changed = full or old_mtime is None or old_mtime != dm

            if changed:
                changed_count += 1
                # 只重扫该目录的直接子项：先删旧行（走 parent 索引），再插入当前子项
                cur = conn.execute("DELETE FROM files WHERE parent=?", (d,))
                deleted = cur.rowcount if cur.rowcount and cur.rowcount > 0 else 0
                rows = []
                append_row = rows.append
                for e in entries:
                    name = e.name
                    try:
                        if e.is_dir(follow_symlinks=False):
                            # 目录项：先判跳过名单，再只用一次 stat 查重解析点（junction/符号链接）
                            if _skip_dir(name):
                                continue
                            st = e.stat(follow_symlinks=False)
                            if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                                continue
                            stack.append((e.path, st.st_mtime_ns))
                            append_row((d, name, name.lower(), 1, 0, 0))
                        elif e.is_file(follow_symlinks=False):
                            st = e.stat(follow_symlinks=False)
                            if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                                continue
                            append_row((d, name, name.lower(), 0, st.st_size, st.st_mtime_ns))
                    except OSError:
                        continue
                if rows:
                    conn.executemany(insert_sql, rows)
                conn.execute("INSERT OR REPLACE INTO dirs(path, mtime) VALUES (?, ?)", (d, dm))
                if dir_mtimes is not None:
                    dir_mtimes[d] = dm
                est_count += len(rows) - deleted
                pending_writes += 1
                now = time.time()
                # 批量提交：约每 0.2s 落一次盘（原先每个目录 commit 一次，全量/增量扫描都卡在 fsync）；
                # 扫描期间本连接可见未提交写，外部读连接只会看到上一次完整提交，不会读到半截目录
                if now - last_commit > 0.2:
                    conn.commit()
                    last_commit = now
                if now - last_tick > 0.25:
                    last_tick = now
                    self.state["count"] = max(0, est_count)
            else:
                # 目录自身未变：只顺着子目录继续下钻。用 scandir 缓存的类型判断目录
                # （免对每个文件做 stat），只对真子目录再 stat 一次过滤 junction / 符号链接
                for e in entries:
                    try:
                        if not e.is_dir(follow_symlinks=False) or _skip_dir(e.name):
                            continue
                        st = e.stat(follow_symlinks=False)
                        if getattr(st, "st_file_attributes", 0) & FILE_ATTRIBUTE_REPARSE_POINT:
                            continue
                    except OSError:
                        continue
                    stack.append((e.path, st.st_mtime_ns))

        if pending_writes:
            conn.commit()
            last_commit = time.time()
        # 清理孤立记录：删除已不存在的目录（及其子树），再删除父目录已不存在的文件行
        if changed_count and not full:
            roots_ph = ",".join("?" * len(roots)) if roots else "''"
            conn.execute(
                "DELETE FROM dirs WHERE path NOT IN"
                " (SELECT parent || '\\' || name FROM files WHERE is_dir=1)"
                " AND path NOT IN (%s)" % roots_ph,
                roots,
            )
            conn.execute("DELETE FROM files WHERE parent NOT IN (SELECT path FROM dirs)")
            conn.commit()


class Searcher:
    """主线程搜索：优先走紧凑内存快照（trigram 分桶倒排 + 字节级精确校验），
    多关键词在快照内按 AND 过滤，未就绪时走 SQLite instr 兜底；结果带 LRU 缓存，索引变更自动失效。"""

    CACHE_MAX = 32
    CAND_LIMIT = 800
    TRIGRAM_BUCKETS = 65536
    TRIGRAM_MASK = TRIGRAM_BUCKETS - 1

    def __init__(self, db_path):
        self.db_path = str(db_path)
        self.conn: sqlite3.Connection | None = None
        self._dv = None            # 上次在主连接上看到的 PRAGMA data_version
        self._mem = None           # 紧凑快照：(low_blob, offs, ids, bucket_offs, flat_trigram_rows)
        self._mem_building = False
        self._last_warm = 0.0
        self._cache: dict[tuple[str, int], list] = {}
        self._cache_order: list[tuple[str, int]] = []

    def _ensure(self):
        if self.conn is not None:
            return self.conn
        if not os.path.exists(self.db_path):
            return None
        try:
            c = sqlite3.connect(self.db_path, timeout=2)
            c.execute("PRAGMA query_only=ON")
            c.execute("PRAGMA mmap_size=268435456")   # 内存映射读，避免每次查询走系统 read
            c.execute("PRAGMA cache_size=-32768")      # 32MB 页缓存
            c.execute("PRAGMA temp_store=MEMORY")
            c.execute("SELECT 1 FROM files LIMIT 1").fetchone()
            self.conn = c
            if self._dv is None:
                self._dv = c.execute("PRAGMA data_version").fetchone()[0]
        except sqlite3.Error:
            return None
        return self.conn

    def close(self) -> None:
        self._mem = None
        self._cache.clear()
        self._cache_order.clear()
        if self.conn is not None:
            try:
                self.conn.close()
            except sqlite3.Error:
                pass
            self.conn = None

    # ---- 紧凑内存快照（后台预载，不阻塞 UI） ----
    def warm_async(self, cooldown: float = 0.8) -> None:
        """后台线程加载/刷新内存快照；已有有效快照时直接复用，不再每次开面板都重建。"""
        if self._mem_building:
            return
        conn = self._ensure()
        if conn is not None:
            try:
                dv = conn.execute("PRAGMA data_version").fetchone()[0]
            except sqlite3.Error:
                dv = None
            if dv != self._dv:
                self._dv = dv
                self._cache.clear()
                self._cache_order.clear()
                self._mem = None
        if self._mem is not None:
            return
        if time.time() - self._last_warm < cooldown:
            return
        self._mem_building = True
        self._last_warm = time.time()
        threading.Thread(target=self._build_mem, daemon=True, name="search-warm").start()

    def warm_sync(self) -> None:
        """同步构建快照（供自检与单测使用）。"""
        self._mem_building = True
        self._last_warm = time.time()
        self._build_mem()

    def _build_mem(self) -> None:
        """在独立只读连接上构建快照；不触碰工作连接，可安全在后台线程执行。"""
        c = None
        try:
            if not os.path.exists(self.db_path):
                return
            c = sqlite3.connect(self.db_path, timeout=2)
            c.execute("PRAGMA query_only=ON")
            ver = c.execute("PRAGMA data_version").fetchone()[0]
            # 流式读取单列，避免 fetchall() 一次性构造 24 万个 Python 元组；
            # low_blob 为小写名称按 \n 分隔的整块字节，offs 为每行起始偏移，ids 为数据库行号。
            cur = c.execute("SELECT id, name_lower FROM files")
            low = bytearray()
            offs = array.array("I")
            ids = array.array("I")
            append_off = offs.append
            append_id = ids.append
            extend = low.extend
            low_append = low.append
            pos = 0
            for rid, name_lower in cur:
                b = name_lower.encode("utf-8")
                append_off(pos)
                append_id(rid)
                extend(b)
                low_append(10)
                pos += len(b) + 1
            append_off(pos)
            ver2 = c.execute("PRAGMA data_version").fetchone()[0]
            if ver != ver2:
                return  # 读取期间索引线程提交了新数据：本次放弃，避免装入半新半旧的快照
            # 用 CSR 扁平数组保存 trigram 倒排：65536 个桶的边界 + 一整块 uint32 行号。
            # 与每桶一个 array 对象相比，消除近 4 万个 Python 对象及数组预留容量，显著降低常驻内存；
            # 查询阶段仍用 bytes.find 精确校验，不会产生误报。
            mask = self.TRIGRAM_MASK
            nb = self.TRIGRAM_BUCKETS
            nrows = len(offs) - 1
            counts = array.array("I", [0]) * nb
            blob = low
            for row_i in range(nrows):
                st = offs[row_i]
                en = offs[row_i + 1] - 1
                for j in range(st, en - 2):
                    k = ((blob[j] * 31 + blob[j + 1]) * 31 + blob[j + 2]) & mask
                    counts[k] += 1
            bucket_offs = array.array("I", [0]) * (nb + 1)
            total = 0
            for k in range(nb):
                bucket_offs[k] = total
                total += counts[k]
            bucket_offs[nb] = total
            pos_arr = array.array("I", bucket_offs[:nb])
            flat = array.array("I", [0]) * total
            for row_i in range(nrows):
                st = offs[row_i]
                en = offs[row_i + 1] - 1
                for j in range(st, en - 2):
                    k = ((blob[j] * 31 + blob[j + 1]) * 31 + blob[j + 2]) & mask
                    p = pos_arr[k]
                    flat[p] = row_i
                    pos_arr[k] = p + 1
            ver2 = c.execute("PRAGMA data_version").fetchone()[0]
            if ver != ver2:
                return
            self._mem = (low, offs, ids, bucket_offs, flat)
        except Exception:
            logging.exception("搜索内存快照构建失败")
        finally:
            if c is not None:
                try:
                    c.close()
                except sqlite3.Error:
                    pass
            self._mem_building = False

    # ---- 查询 ----
    def search(self, query: str, limit: int = 60):
        """返回 [(name, full_path, is_dir), ...]。"""
        conn = self._ensure()
        q = query.strip().lower()
        if conn is None or not q:
            return []
        try:
            dv = conn.execute("PRAGMA data_version").fetchone()[0]
        except sqlite3.Error:
            dv = None
        if dv != self._dv:
            # 其他连接（索引线程）提交了写操作：缓存与内存快照全部作废，退回 SQLite 路径，
            # 同时安排后台重建快照，下一轮查询自动回到快速路径
            self._dv = dv
            self._cache.clear()
            self._cache_order.clear()
            self._mem = None
            self.warm_async(cooldown=0.5)
        key = (q, limit)
        hit = self._cache.get(key)
        if hit is not None:
            return hit
        res = None
        snap = self._mem
        if snap is not None:
            try:
                res = self._mem_search(snap, q, limit)
            except Exception:
                logging.exception("内存搜索失败，回退 SQLite")
                res = None
        if res is None:
            res = self._sql_search(conn, q, limit)
        self._cache[key] = res
        self._cache_order.append(key)
        if len(self._cache_order) > self.CACHE_MAX:
            old = self._cache_order.pop(0)
            self._cache.pop(old, None)
        return res

    @staticmethod
    def _prefix_rows(conn, q: str, limit: int):
        """按 name_lower 索引取精确/前缀匹配；用于保证常见短词不会因候选上限漏掉精确项。"""
        upper = q + "\U0010ffff"
        return conn.execute(
            "SELECT id, name, parent, is_dir FROM files"
            " WHERE name_lower >= ? AND name_lower < ?"
            " ORDER BY CASE WHEN name_lower = ? THEN 0 ELSE 1 END,"
            " length(name_lower), parent LIMIT ?",
            (q, upper, q, limit),
        ).fetchall()

    def _mem_search(self, snap, q: str, limit: int):
        blob, offs, ids, bucket_offs, flat = snap
        tokens = q.split()
        if not tokens:
            return []
        token_bytes = [t.encode("utf-8") for t in tokens]
        conn = self._ensure()
        if conn is None:
            return None
        out: list[tuple[str, str, bool]] = []
        seen_paths: set[str] = set()
        if len(token_bytes) == 1:
            try:
                prefix_rows = self._prefix_rows(conn, q, limit)
            except sqlite3.Error:
                logging.exception("前缀搜索失败，回退 SQLite")
                return None
            for _rid, name, parent, is_dir in prefix_rows:
                path = os.path.join(parent, name)
                if path not in seen_paths:
                    seen_paths.add(path)
                    out.append((name, path, is_dir))
            if len(out) >= limit:
                return out[:limit]

        n = len(offs) - 1
        cap = self.CAND_LIMIT
        qb = q.encode("utf-8")
        qlen = len(qb)
        shift = max(1, (n - 1).bit_length())
        i_mask = (1 << shift) - 1
        len_bits = 11
        find = blob.find
        seen = set()
        keys = []
        keys_append = keys.append
        offs_get = offs

        if len(token_bytes) == 1 and len(token_bytes[0]) < 3:
            # 1-2 个字节的极短查询无法使用 trigram：仍走整块 bytes.find 扫描
            tb = token_bytes[0]
            start = 0
            tlen = len(tb)
            occ = 0
            while occ < cap:
                p = find(tb, start)
                if p < 0:
                    break
                occ += 1
                i = bisect.bisect_right(offs, p) - 1
                if i not in seen:
                    seen.add(i)
                    st = offs_get[i]
                    en = offs_get[i + 1] - 1
                    if p == st:
                        rank = 0 if en - st == tlen else 1
                    else:
                        rank = 2
                    name_len = en - st
                    keys_append((rank << (len_bits + shift)) | (min(name_len, 2047) << shift) | i)
                start = p + 1
        else:
            # 多关键词中只要至少一个词 >=3 字节，就能用它的 trigram 桶生成候选，
            # 其余 1–2 字节短词在候选校验阶段用 bytes.find 一并过滤，无需退回 SQLite。
            # 只有所有关键词都短于 3 字节时才走 SQLite 兜底（这种查询很少见）。
            if all(len(t) < 3 for t in token_bytes):
                return None
            # 选所有可用 trigram 桶中最短的一个做候选集
            best_start = best_end = 0
            best_len = 1 << 60
            for tb in token_bytes:
                if len(tb) < 3:
                    continue
                for j in range(len(tb) - 2):
                    k = ((tb[j] * 31 + tb[j + 1]) * 31 + tb[j + 2]) & self.TRIGRAM_MASK
                    a = bucket_offs[k]
                    b = bucket_offs[k + 1]
                    if a == b:
                        return out
                    la = b - a
                    if la < best_len:
                        best_start, best_end = a, b
                        best_len = la
            if best_len == 0:
                return out
            single = len(token_bytes) == 1
            tb0 = token_bytes[0]
            for pos in range(best_start, best_end):
                i = flat[pos]
                if i in seen:
                    continue
                st = offs_get[i]
                en = offs_get[i + 1] - 1
                if single:
                    p = find(tb0, st, en)
                    if p < 0:
                        continue
                    if p == st:
                        rank = 0 if en - st == qlen else 1
                    else:
                        rank = 2
                else:
                    ok = True
                    for tb in token_bytes:
                        if find(tb, st, en) < 0:
                            ok = False
                            break
                    if not ok:
                        continue
                    p = find(qb, st, en)
                    rank = 0 if (p == st and en - st == qlen) else (1 if p == st else 2)
                seen.add(i)
                name_len = en - st
                keys_append((rank << (len_bits + shift)) | (min(name_len, 2047) << shift) | i)
                if len(seen) >= cap:
                    break

        if not keys:
            return out
        keys.sort()
        top_ids = [ids[key & i_mask] for key in keys[:limit]]
        if not top_ids:
            return out
        ph = ",".join("?" * len(top_ids))
        try:
            rows = conn.execute(
                "SELECT id, name, parent, is_dir FROM files WHERE id IN (%s)" % ph, top_ids
            ).fetchall()
        except sqlite3.Error:
            logging.exception("内存搜索回表失败，回退 SQLite")
            return None
        rowmap = {r[0]: (r[1], r[2], r[3]) for r in rows}
        for rid in top_ids:
            row = rowmap.get(rid)
            if row is None:
                continue
            name, parent, is_dir = row
            path = os.path.join(parent, name)
            if path in seen_paths:
                continue
            seen_paths.add(path)
            out.append((name, path, is_dir))
            if len(out) >= limit:
                break
        return out[:limit]

    @staticmethod
    def _sql_search(conn, q: str, limit: int):
        tokens = q.split()
        out: list[tuple[str, str, bool]] = []
        seen_paths: set[str] = set()
        # 单关键词先用 name_lower 索引取出全部精确/前缀匹配，避免下面候选截断遗漏
        if len(tokens) == 1:
            try:
                prefix_rows = Searcher._prefix_rows(conn, q, limit)
            except sqlite3.Error:
                logging.exception("搜索失败")
                return []
            for _rid, name, parent, is_dir in prefix_rows:
                path = os.path.join(parent, name)
                if path not in seen_paths:
                    seen_paths.add(path)
                    out.append((name, path, is_dir))
            if len(out) >= limit:
                return out[:limit]
        where = " AND ".join(["instr(name_lower, ?) > 0"] * len(tokens))
        # 两阶段：内层截取候选行（避免对上百万匹配行整体排序），
        # 外层再按 精确匹配 / 前缀匹配 / 名字长度 排序取前 limit 条。
        # 用 instr 子串判断替代 LIKE '%..%'（免通配符转义，SQLite 内部字节查找更快）
        cand_limit = 800 + len(out)
        sql = (
            "SELECT name, parent, is_dir FROM ("
            " SELECT name, parent, is_dir, name_lower FROM files WHERE " + where + " LIMIT ?"
            ") ORDER BY CASE WHEN name_lower = ? THEN 0"
            " WHEN instr(name_lower, ?) = 1 THEN 1 ELSE 2 END,"
            " length(name), parent LIMIT ?"
        )
        params = list(tokens) + [cand_limit, q, q, limit]
        try:
            rows = conn.execute(sql, params).fetchall()
        except sqlite3.Error:
            logging.exception("搜索失败")
            return []
        for name, parent, is_dir in rows:
            path = os.path.join(parent, name)
            if path in seen_paths:
                continue
            seen_paths.add(path)
            out.append((name, path, is_dir))
            if len(out) >= limit:
                break
        return out[:limit]


# ==========================================================================
# 贴图窗口
# ==========================================================================
class _DibZoomScaler:
    """复用源位图与 DC 的 GDI HALFTONE 缩放器。
    源图 BGRA 只在初始化时写入一次持久 DIB，缩放动画每帧不再重建源位图、
    不再做整图 Python RGB->BGRA 通道重排，单帧耗时大幅下降且不泄漏 GDI 句柄。"""

    def __init__(self, rgb: bytes, w: int, h: int):
        self.rgb = rgb
        self.w, self.h = w, h
        self._closed = False
        self._old_src = None
        self.hbmp_src = None
        self.src_dc = self.dst_dc = None
        self.hdc_screen = None
        n = w * h
        bgra = bytearray(n * 4)
        bgra[0::4] = rgb[2::3]
        bgra[1::4] = rgb[1::3]
        bgra[2::4] = rgb[0::3]
        bgra[3::4] = b"\xff" * n
        self.hdc_screen = user32.GetDC(None)
        self.src_dc = gdi32.CreateCompatibleDC(self.hdc_screen)
        self.dst_dc = gdi32.CreateCompatibleDC(self.hdc_screen)
        if not self.hdc_screen or not self.src_dc or not self.dst_dc:
            self.close()
            raise OSError("创建缩放 DC 失败")
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth, bi.bmiHeader.biHeight = w, -h
        bi.bmiHeader.biPlanes, bi.bmiHeader.biBitCount = 1, 32
        bits_src = c_void()
        self.hbmp_src = gdi32.CreateDIBSection(
            self.src_dc, ctypes.byref(bi), 0, ctypes.byref(bits_src), None, 0)
        if not self.hbmp_src:
            self.close()
            raise OSError("创建源 DIB 失败")
        self._old_src = gdi32.SelectObject(self.src_dc, self.hbmp_src)
        ctypes.memmove(bits_src, bytes(bgra), n * 4)
        gdi32.SetStretchBltMode(self.dst_dc, 4)  # HALFTONE
        gdi32.SetBrushOrgEx(self.dst_dc, 0, 0, None)

    def scale_ppm(self, nw: int, nh: int) -> bytes:
        if self._closed:
            raise OSError("缩放器已关闭")
        if (nw, nh) == (self.w, self.h):
            return rgb_to_ppm(self.rgb, self.w, self.h)
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth, bi.bmiHeader.biHeight = nw, -nh
        bi.bmiHeader.biPlanes, bi.bmiHeader.biBitCount = 1, 32
        bits_dst = c_void()
        hbmp_dst = gdi32.CreateDIBSection(
            self.dst_dc, ctypes.byref(bi), 0, ctypes.byref(bits_dst), None, 0)
        if not hbmp_dst:
            raise OSError("创建目标 DIB 失败")
        old_dst = gdi32.SelectObject(self.dst_dc, hbmp_dst)
        try:
            gdi32.SetStretchBltMode(self.dst_dc, 4)
            gdi32.SetBrushOrgEx(self.dst_dc, 0, 0, None)
            if not gdi32.StretchBlt(self.dst_dc, 0, 0, nw, nh,
                                   self.src_dc, 0, 0, self.w, self.h, SRCCOPY):
                raise OSError("StretchBlt 失败")
            buf = ctypes.string_at(bits_dst, nw * nh * 4)
        finally:
            gdi32.SelectObject(self.dst_dc, old_dst)
            gdi32.DeleteObject(hbmp_dst)
        rgb_out = _bgra_to_rgb(buf, nw * nh)
        return rgb_to_ppm(rgb_out, nw, nh)

    def close(self):
        if self._closed:
            return
        self._closed = True
        if self.src_dc and self._old_src:
            gdi32.SelectObject(self.src_dc, self._old_src)
            self._old_src = None
        if self.hbmp_src:
            gdi32.DeleteObject(self.hbmp_src)
            self.hbmp_src = None
        if self.src_dc:
            gdi32.DeleteDC(self.src_dc)
            self.src_dc = None
        if self.dst_dc:
            gdi32.DeleteDC(self.dst_dc)
            self.dst_dc = None
        if self.hdc_screen:
            user32.ReleaseDC(None, self.hdc_screen)
            self.hdc_screen = None


def win_rect_tuple(win):
    """返回窗口顶层外框 HWND 的真实物理屏幕矩形 (left, top, width, height)。"""
    try:
        fh = int(win.wm_frame(), 16)
    except Exception:
        fh = win.winfo_id()
    r = wt.RECT()
    if user32.GetWindowRect(c_void(fh), ctypes.byref(r)):
        return (r.left, r.top, r.right - r.left, r.bottom - r.top)
    return (win.winfo_x(), win.winfo_y(), win.winfo_width(), win.winfo_height())


class Pin:
    ZOOM_MIN = 0.25          # 最小约 25%
    ZOOM_MAX = 4.0           # 最大约 400%
    ZOOM_STEP = 1.12         # 每个滚轮格位的缩放步进（按整数格计数，往返对称）
    ZOOM_MAX_PIXELS = 9_000_000
    ZOOM_TAU_MS = 40.0       # 指数平滑时间常数（连续滚动速度不重启、不急停急起）
    ZOOM_FRAME_MS = 22       # 目标帧间隔（按本帧耗时扣除延时，保持稳定节奏）
    ANIM_2PASS_LIMIT = 1_400_000  # 动画中间帧直接 HALFTONE 的像素上限，超出走半尺寸+第二级放大

    def __init__(self, app: "App", rgb: bytes, w: int, h: int, x: int, y: int, png: bytes):
        self.app = app
        self.rgb = rgb
        self.w = w
        self.h = h
        self.png = png
        self.base = tk.PhotoImage(data=png)
        self.cur_img = self.base
        self.zoom = 1.0           # 当前显示倍率
        self._zoom_to = 1.0       # 动画目标倍率
        self._zoom_steps = 0      # 相对 100% 的整数滚轮格数（对称缩放，往返严格回 1.0）
        self._zoom_job = None
        self._last_tick = 0.0
        # 精确浮点中心锚点：缩放全程围绕它计算，不从上一次取整后的窗口坐标反推
        self._cx = x + w / 2.0
        self._cy = y + h / 2.0
        self._fx, self._fy = float(x), float(y)
        self._applied_rect = (x, y, w, h)
        self._anim_scaler = None
        self._full_scaler = None
        self._direct_active = True    # 贴图窗口始终由自绘 WM_PAINT 直接输出当前帧（避免 Tk 擦黑底造成闪帧）
        self._direct_full = True      # 静态/收敛/100% 使用全分辨率源 DIB 自绘
        self._blit_idle = False       # 兼容旧字段（自绘后不再需要 after_idle 补绘排队）
        self._wheel_acc = 0           # 缩放滚轮 delta 累积（处理系统合并 delta=240 与触控板小步进）
        self._alpha_acc = 0           # 透明度滚轮 delta 累积
        self.cur_w, self.cur_h = w, h
        self.alpha = 1.0
        self._closed = False
        self._native_procs = []     # 保持子类化回调引用，防止被回收
        self._native_old = {}       # hwnd -> 原窗口过程地址
        # 分层显示窗口状态：可见画面全部由该窗口通过 UpdateLayeredWindow 原子提交
        self._layer_hwnd = 0
        self._layer_dc = None
        self._layer_screen_dc = None
        self._layer_bmp = None
        self._layer_old_bmp = None
        self._layer_size = (0, 0)
        # 动画中间帧两段缩放用的半尺寸中间位图
        self._mid_dc = None
        self._mid_bmp = None
        self._mid_old_bmp = None
        self._mid_size = (0, 0)
        self._key_poll_id = None    # 分层窗口快捷键队列的定时消费句柄

        self.win = tk.Toplevel(app.root)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        # 贴图本身不要任何彩色边框（之前 1px 蓝色描边会在缩放/贴边时露出来）
        self.win.configure(bg="#000000")
        self.label = tk.Label(self.win, bd=0, bg="#000000", image=self.base)
        self.label.pack(fill="both", expand=True)
        # 1×1 占位图像：直绘期间设给 Label，避免 Label 尺寸大于图像时四周画出大块黑边
        self._ph_img = tk.PhotoImage(width=1, height=1)
        self.win.geometry(f"{w}x{h}")
        self._set_frame_rect(x, y, w, h)

        self.menu = tk.Menu(self.win, tearoff=0)
        self.menu.add_command(label="复制  Ctrl+C", command=self.copy)
        self.menu.add_command(label="另存为 PNG  Ctrl+S", command=self.save)
        self.menu.add_separator()
        self.menu.add_command(label="水平翻转（镜像）", command=self.flip_horizontal)
        self.menu.add_command(label="垂直翻转（镜像）", command=self.flip_vertical)
        self.menu.add_command(label="顺时针旋转 90°", command=self.rotate_cw)
        self.menu.add_separator()
        self.menu.add_command(label="关闭  Esc", command=lambda: self.close(defer=True))

        self.dx = self.dy = 0
        # label 回调统一返回 "break" 阻断 bindtags 冒泡，因此 label 与 win 同时绑定不会双触发：
        # 静态与直绘状态下事件落在 label 上由 label 消费一次；Windows 若将滚轮直接投递给焦点窗口
        # win 时由 win 上的绑定接管，保证各种投递路径下交互都连续有效。
        self.label.bind("<ButtonPress-1>", self._on_press)
        self.label.bind("<B1-Motion>", self._on_drag)
        self.label.bind("<ButtonRelease-3>", self._on_menu)
        self.label.bind("<MouseWheel>", self._on_wheel)
        self.label.bind("<Control-MouseWheel>", self._on_ctrl_wheel)
        self.label.bind("<Double-Button-1>", lambda e: (self.copy_and_close(), "break")[1])
        # 自绘模式下重绘完全由 WM_PAINT 钩子与 _invalidate 驱动，保留 Tk 事件绑定作为兼容兜底
        self.label.bind("<Expose>", self._on_label_redraw, add="+")
        self.label.bind("<Configure>", self._on_label_redraw, add="+")
        self.win.bind("<ButtonPress-1>", self._on_press)
        self.win.bind("<B1-Motion>", self._on_drag)
        self.win.bind("<ButtonRelease-3>", self._on_menu)
        self.win.bind("<MouseWheel>", self._on_wheel)
        self.win.bind("<Control-MouseWheel>", self._on_ctrl_wheel)
        self.win.bind("<Double-Button-1>", lambda e: (self.copy_and_close(), "break")[1])
        self.win.bind("<Expose>", self._on_win_expose)
        self.win.bind("<Escape>", lambda e: (self.close(), "break")[1])
        self.win.bind("<Control-c>", lambda e: (self.copy(), "break")[1])
        # 保存用 Ctrl+S 而不是单键 S：中文输入法开启时单字母会被输入法拦截去组字
        self.win.bind("<Control-s>", lambda e: (self.save(), "break")[1])
        # Label 变为自绘窗口：WM_ERASEBKGND 不擦底色、WM_PAINT 直接 StretchBlt 当前帧，
        # 彻底避开 Tk 默认“擦黑底 + 1×1 占位图”的中间态，缩放不再闪黑帧。
        # 先 update_idletasks 让 Tk 创建并映射外框 TkTopLevel，再子类化三层窗口，
        # 保证外框同样被接管（否则 Tk 会从外框 WM_SIZE 感知尺寸变化并重绘覆盖自绘帧）。
        try:
            self.win.update_idletasks()
        except tk.TclError:
            pass
        self._install_paint_hook()
        try:
            self.win.focus_force()
            activate_top_window(self.win.winfo_id())
        except tk.TclError:
            pass
        self._invalidate()
        self._layer_create()

    def _set_frame_rect(self, nx: int, ny: int, nw: int, nh: int):
        """更新贴图窗口的位置与尺寸（屏幕坐标，单位物理像素）。

        安装绘制钩子之前使用 Tcl geometry 完成首次布局；之后改用 Win32 SetWindowPos
        直接设置外框与子窗口几何，避免 Tk 感知尺寸变化后调度自身的 Label 重排/BitBlt 重绘
        覆盖自绘帧（Tk 默认以原始 1:1 尺寸居中绘制 PhotoImage，会在四周留下黑边）。
        """
        if not self._native_old:
            self.win.geometry(f"{nw}x{nh}+{nx}+{ny}")
            return
        try:
            fh = int(self.win.wm_frame(), 16)
        except Exception:
            fh = self.win.winfo_id()
        flags = SWP_NOZORDER | SWP_NOACTIVATE
        user32.SetWindowPos(c_void(fh), None, nx, ny, nw, nh, flags)
        user32.SetWindowPos(c_void(self.win.winfo_id()), None, 0, 0, nw, nh, flags)
        user32.SetWindowPos(c_void(self.label.winfo_id()), None, 0, 0, nw, nh, flags)

    # ---- 分层显示窗口（缩放动画的可见画面由它原子提交） ----
    def _layer_create(self):
        """创建贴图的分层显示窗口并输出初始帧。

        SetWindowPos 改几何与 GDI 重绘是两条独立路径，DWM 可能在两者之间合成出
        “新窗口尺寸 + 上一帧画面”的中间帧造成缩放抖动。改用 UpdateLayeredWindow
        把位置、尺寸、像素、透明度放进同一次提交，DWM 只会看到完整的上一帧或完整的新帧。
        Tk 窗口转为完全透明的纯输入层：继续接收鼠标/滚轮/键盘事件与右键菜单。
        """
        if self._layer_hwnd or self._closed:
            return
        x, y, w, h = self._applied_rect
        hwnd = create_layer_window(x, y, w, h)
        if not hwnd:
            logging.warning("创建贴图分层显示窗口失败，退回 Tk 窗口自绘输出")
            return
        self._layer_screen_dc = user32.GetDC(None)
        self._layer_dc = gdi32.CreateCompatibleDC(self._layer_screen_dc)
        self._mid_dc = gdi32.CreateCompatibleDC(self._layer_screen_dc)
        if not self._layer_screen_dc or not self._layer_dc or not self._mid_dc:
            logging.warning("创建贴图分层显示 DC 失败，退回 Tk 窗口自绘输出")
            self._layer_destroy()
            return
        self._layer_hwnd = hwnd
        _LAYER_KEY_HANDLERS[int(hwnd)] = self._layer_key
        self._layer_present(x, y, w, h, render=True)
        try:
            # Tk 窗口只当输入层：alpha=0 的分层窗口会被系统从鼠标命中测试中剔除（点击直接穿透
            # 到桌面），因此留 1% 不透明度（在分层窗口下方被完全盖住，视觉不可见）以保留命中。
            self.win.attributes("-alpha", 0.01)
        except tk.TclError:
            pass
        # 新建的分层显示窗口会顶到前台抢走焦点，重新把前台还给 Tk 输入窗口（再把显示层提到最上）。
        self._restore_tk_foreground()
        self._key_poll_id = self.app.root.after(30, self._poll_layer_keys)

    def _restore_tk_foreground(self):
        """把前台焦点交还给 Tk 输入窗口，显示层保持置顶但不激活。"""
        try:
            fh = int(self.win.wm_frame(), 16)
        except Exception:
            fh = 0
        if fh:
            activate_top_window(fh)
        self._layer_raise()

    def _layer_key(self, vk: int) -> bool:
        """分层显示窗口处于前台时解释快捷键：Esc 关闭、Ctrl+C 复制、Ctrl+S 保存。

        在窗口过程里只判断并入队，由 _poll_layer_keys 在 Tk 上下文中执行。
        """
        if vk == 0x1B:
            _LAYER_KEY_QUEUE.append((self, vk))
            return True
        ctrl = (user32.GetKeyState(0x11) & 0x8000) != 0
        if ctrl and vk in (0x43, 0x53):
            _LAYER_KEY_QUEUE.append((self, vk))
            return True
        return False

    def _poll_layer_keys(self):
        """定时消费分层窗口转来的快捷键队列（Esc 关闭 / Ctrl+C 复制 / Ctrl+S 保存）。"""
        self._key_poll_id = None
        if self._closed:
            return
        try:
            for i in range(len(_LAYER_KEY_QUEUE) - 1, -1, -1):
                owner, vk = _LAYER_KEY_QUEUE[i]
                if owner._closed:
                    _LAYER_KEY_QUEUE.pop(i)
                elif owner is self:
                    _LAYER_KEY_QUEUE.pop(i)
                    if vk == 0x1B:
                        self.close()
                        return
                    if vk == 0x43:
                        self.copy()
                    elif vk == 0x53:
                        self.save()
        finally:
            if not self._closed:
                self._key_poll_id = self.app.root.after(30, self._poll_layer_keys)

    def _layer_ensure_bitmap(self, w: int, h: int) -> bool:
        """保证分层窗口的 32 位 DIB 与目标像素尺寸一致（尺寸变化时重建）。"""
        if self._layer_bmp and self._layer_size == (w, h):
            return True
        if not self._layer_dc:
            return False
        if self._layer_bmp:
            gdi32.SelectObject(self._layer_dc, self._layer_old_bmp)
            gdi32.DeleteObject(self._layer_bmp)
            self._layer_bmp = None
            self._layer_old_bmp = None
            self._layer_size = (0, 0)
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth, bi.bmiHeader.biHeight = w, -h
        bi.bmiHeader.biPlanes, bi.bmiHeader.biBitCount = 1, 32
        bits = c_void()
        hbmp = gdi32.CreateDIBSection(self._layer_dc, ctypes.byref(bi), 0,
                                      ctypes.byref(bits), None, 0)
        if not hbmp:
            logging.warning("贴图分层位图创建失败 %sx%s", w, h)
            return False
        self._layer_old_bmp = gdi32.SelectObject(self._layer_dc, hbmp)
        self._layer_bmp = hbmp
        self._layer_size = (w, h)
        return True

    def _ensure_mid_bitmap(self, w: int, h: int) -> bool:
        """保证动画中间帧的半尺寸过渡位图与目标尺寸一致（尺寸变化时重建）。"""
        if self._mid_bmp and self._mid_size == (w, h):
            return True
        if not self._mid_dc:
            return False
        if self._mid_bmp:
            gdi32.SelectObject(self._mid_dc, self._mid_old_bmp)
            gdi32.DeleteObject(self._mid_bmp)
            self._mid_bmp = None
            self._mid_old_bmp = None
            self._mid_size = (0, 0)
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth, bi.bmiHeader.biHeight = w, -h
        bi.bmiHeader.biPlanes, bi.bmiHeader.biBitCount = 1, 32
        bits = c_void()
        hbmp = gdi32.CreateDIBSection(self._mid_dc, ctypes.byref(bi), 0,
                                      ctypes.byref(bits), None, 0)
        if not hbmp:
            return False
        self._mid_old_bmp = gdi32.SelectObject(self._mid_dc, hbmp)
        self._mid_bmp = hbmp
        self._mid_size = (w, h)
        return True

    @staticmethod
    def _stretch_halftone(sc, dst_dc, nw: int, nh: int) -> bool:
        """HALFTONE 高质量拉伸到目标 DC。"""
        gdi32.SetStretchBltMode(dst_dc, HALFTONE_MODE)
        gdi32.SetBrushOrgEx(dst_dc, 0, 0, None)
        return bool(gdi32.StretchBlt(dst_dc, 0, 0, nw, nh,
                                     sc.src_dc, 0, 0, sc.w, sc.h, SRCCOPY))

    def _layer_scale_into(self, sc, nw: int, nh: int) -> bool:
        """把缩放源渲染进分层位图。

        收敛帧与中小尺寸帧直接 HALFTONE；动画中间帧超过 ANIM_2PASS_LIMIT 像素时，
        先 HALFTONE 到约一半尺寸再用最近邻二级放大：GDI HALFTONE 耗时随目标面积线性增长
        （实测 2300x1439 约 19ms、3117x1948 约 35ms），两段方案把中间帧压到 ~10ms 内，
        保证 60fps 附近的动画帧节奏；停手后的高清帧仍走原分辨率直绘保证清晰度。
        """
        area = nw * nh
        if self._direct_full or area <= self.ANIM_2PASS_LIMIT:
            return self._stretch_halftone(sc, self._layer_dc, nw, nh)
        ratio = math.sqrt(self.ANIM_2PASS_LIMIT / float(area))
        mw = max(2, int(round(nw * ratio)))
        mh = max(2, int(round(nh * ratio)))
        if not self._ensure_mid_bitmap(mw, mh):
            return self._stretch_halftone(sc, self._layer_dc, nw, nh)
        self._stretch_halftone(sc, self._mid_dc, mw, mh)
        gdi32.SetStretchBltMode(self._layer_dc, COLORONCOLOR_MODE)
        if not gdi32.StretchBlt(self._layer_dc, 0, 0, nw, nh,
                                self._mid_dc, 0, 0, mw, mh, SRCCOPY):
            return self._stretch_halftone(sc, self._layer_dc, nw, nh)
        return True

    def _layer_present(self, nx: int, ny: int, nw: int, nh: int, render: bool = True):
        """把当前帧一次性提交给 DWM：位置、尺寸、像素、透明度同帧生效。

        render=True 先用 HALFTONE 把当前缩放源拉伸到目标尺寸再提交（缩放/换图时）；
        render=False 复用已有位图，仅更新位置或透明度（拖动、Ctrl+滚轮）。
        """
        if self._closed or not self._layer_hwnd:
            return
        try:
            if not self._layer_ensure_bitmap(nw, nh):
                return
            if render:
                sc = self._get_full_scaler() if self._direct_full else self._get_anim_scaler()
                if not self._layer_scale_into(sc, nw, nh):
                    logging.warning("贴图分层 StretchBlt 失败")
                    return
            pt_dst = wt.POINT(int(nx), int(ny))
            pt_src = wt.POINT(0, 0)
            sz = SIZE_T(int(nw), int(nh))
            bf = BLENDFUNCTION(AC_SRC_OVER, 0,
                               max(1, min(255, int(round(self.alpha * 255)))), 0)
            ok = user32.UpdateLayeredWindow(
                self._layer_hwnd, self._layer_screen_dc, ctypes.byref(pt_dst),
                ctypes.byref(sz), self._layer_dc, ctypes.byref(pt_src),
                0, ctypes.byref(bf), ULW_ALPHA)
            if not ok:
                logging.warning("UpdateLayeredWindow 失败 err=%s", ctypes.get_last_error())
        except Exception:
            logging.exception("贴图分层提交失败")

    def _layer_raise(self):
        """确保分层显示窗口压在本贴图的 Tk 输入窗口之上。"""
        if self._closed or not self._layer_hwnd:
            return
        try:
            user32.SetWindowPos(self._layer_hwnd, c_void(-1), 0, 0, 0, 0,
                                SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE)
        except Exception:
            pass

    def _layer_destroy(self):
        hwnd = self._layer_hwnd
        self._layer_hwnd = 0
        if hwnd:
            _LAYER_KEY_HANDLERS.pop(int(hwnd), None)
            try:
                user32.DestroyWindow(hwnd)
            except Exception:
                pass
        if self._layer_dc:
            try:
                if self._layer_bmp:
                    gdi32.SelectObject(self._layer_dc, self._layer_old_bmp)
                    gdi32.DeleteObject(self._layer_bmp)
                gdi32.DeleteDC(self._layer_dc)
            except Exception:
                pass
            self._layer_dc = None
            self._layer_bmp = None
            self._layer_old_bmp = None
        if self._mid_dc:
            try:
                if self._mid_bmp:
                    gdi32.SelectObject(self._mid_dc, self._mid_old_bmp)
                    gdi32.DeleteObject(self._mid_bmp)
                gdi32.DeleteDC(self._mid_dc)
            except Exception:
                pass
            self._mid_dc = None
            self._mid_bmp = None
            self._mid_old_bmp = None
        if self._layer_screen_dc:
            try:
                user32.ReleaseDC(None, self._layer_screen_dc)
            except Exception:
                pass
            self._layer_screen_dc = None
        self._layer_size = (0, 0)
        self._mid_size = (0, 0)

    # ---- 拖动 ----
    def _on_press(self, e):
        self.dx = e.x_root - self._applied_rect[0]
        self.dy = e.y_root - self._applied_rect[1]
        try:
            self.win.focus_force()
        except tk.TclError:
            pass
        self._layer_raise()
        return "break"

    def _on_drag(self, e):
        nx, ny = e.x_root - self.dx, e.y_root - self.dy
        self._fx, self._fy = float(nx), float(ny)
        self._cx, self._cy = nx + self.cur_w / 2.0, ny + self.cur_h / 2.0
        self._applied_rect = (nx, ny, self.cur_w, self.cur_h)
        self._set_frame_rect(nx, ny, self.cur_w, self.cur_h)
        if self._layer_hwnd:
            self._layer_present(nx, ny, self.cur_w, self.cur_h, render=False)
        elif self._direct_active:
            self._invalidate()
        return "break"

    def _on_menu(self, e):
        # 右键松开时弹出菜单：此时右键已释放，原生菜单 grab 与模态循环工作正常。
        try:
            self.menu.tk_popup(e.x_root, e.y_root)
        finally:
            self.menu.grab_release()
        return "break"

    def _on_ctrl_wheel(self, e):
        if e.delta == 0:
            return "break"
        self._alpha_acc += e.delta
        steps = math.trunc(self._alpha_acc / 120.0)
        self._alpha_acc -= steps * 120
        if steps == 0:
            return "break"
        self.alpha = round(max(0.2, min(1.0, self.alpha + 0.1 * steps)), 2)
        if self._layer_hwnd:
            # 透明度直接写进分层提交，Tk 输入层始终保持全透明
            x, y, w, h = self._applied_rect
            self._layer_present(x, y, w, h, render=False)
        else:
            try:
                self.win.attributes("-alpha", self.alpha)
            except tk.TclError:
                pass
        toast(self.app, f"不透明度 {int(round(self.alpha * 100))}%",
              self._applied_rect[0], self._applied_rect[1] - 34, 900)
        return "break"

    def _apply_pixels(self, rgb: bytes, w: int, h: int):
        """替换贴图像素（重置缩放），保持窗口左上角位置不变。"""
        png = rgb_to_png(rgb, w, h)
        self.rgb, self.w, self.h, self.png = rgb, w, h, png
        self.base = tk.PhotoImage(data=png)
        self._zoom_job_cancel()
        self._close_scalers()
        self._zoom_steps = 0
        self._wheel_acc = 0
        self._direct_active = True
        self._direct_full = True
        self.zoom = self._zoom_to = 1.0
        self.cur_img = self.base
        self.cur_w, self.cur_h = w, h
        x0, y0 = self._applied_rect[0], self._applied_rect[1]
        self._fx, self._fy = float(x0), float(y0)
        self._cx, self._cy = x0 + w / 2.0, y0 + h / 2.0
        self._applied_rect = (x0, y0, w, h)
        self._set_frame_rect(x0, y0, w, h)
        self._flush_paint()
        if self._layer_hwnd:
            self._layer_present(x0, y0, w, h, render=True)
        else:
            self._invalidate()

    def flip_horizontal(self):
        self._apply_pixels(flip_h(self.rgb, self.w, self.h), self.w, self.h)

    def flip_vertical(self):
        self._apply_pixels(flip_v(self.rgb, self.w, self.h), self.w, self.h)

    def rotate_cw(self):
        rgb, nw, nh = rotate90_cw(self.rgb, self.w, self.h)
        self._apply_pixels(rgb, nw, nh)

    def _steps_bounds(self):
        max_zoom = min(self.ZOOM_MAX, (self.ZOOM_MAX_PIXELS / max(1, self.w * self.h)) ** 0.5)
        log_step = math.log(self.ZOOM_STEP)
        s_min = int(math.ceil(math.log(self.ZOOM_MIN) / log_step - 1e-9))
        s_max = int(math.floor(math.log(max_zoom) / log_step + 1e-9))
        return s_min, s_max

    def _on_wheel(self, e):
        if e.delta == 0:
            return "break"
        # 按 120（WHEEL_DELTA）累积折算格数：Windows 卡顿时会把多格合并成 delta=240/360，
        # 高精度触控板则常发 delta=30/60，累积折算既不漏掉合并格也不会把微步进当成一整格。
        self._wheel_acc += e.delta
        delta_steps = math.trunc(self._wheel_acc / 120.0)
        self._wheel_acc -= delta_steps * 120
        if delta_steps == 0:
            return "break"
        s_min, s_max = self._steps_bounds()
        new_steps = max(s_min, min(s_max, self._zoom_steps + delta_steps))
        if new_steps == self._zoom_steps:
            return "break"
        self._zoom_steps = new_steps
        self._zoom_to = self.ZOOM_STEP ** new_steps if new_steps else 1.0
        if self._zoom_job is None:
            # 新一轮缩放：锚点中心夹在屏幕可视区内（只夹一次，缩放途中绝不再夹位置，
            # 避免边缘夹持与放开之间来回拉扯造成偏移/跳动）。
            vx0, vy0, vw, vh = virtual_screen()
            self._cx = max(vx0, min(self._cx, vx0 + vw))
            self._cy = max(vy0, min(self._cy, vy0 + vh))
            self._last_tick = 0.0  # 首帧按固定步长启动，立即产生可见反馈
            self._animate_zoom()
        return "break"

    def _zoom_job_cancel(self):
        if self._zoom_job is not None:
            try:
                self.win.after_cancel(self._zoom_job)
            except tk.TclError:
                pass
            self._zoom_job = None
        self._last_tick = 0.0

    def _animate_zoom(self):
        if self._closed:
            self._zoom_job = None
            return
        t_start = time.perf_counter()
        dt_ms = 16.0 if not self._last_tick else min(50.0, max(1.0, (t_start - self._last_tick) * 1000.0))
        self._last_tick = t_start
        # 连续指数趋近：滚轮只更新目标倍率不打断曲线；按真实帧间隔 dt 计算步长，
        # 帧率高低变化时速度依然连续稳定，不会一顿一顿或忽快忽慢。
        k = 1.0 - math.exp(-dt_ms / self.ZOOM_TAU_MS)
        z = self.zoom + (self._zoom_to - self.zoom) * k
        eps = max(0.0006, self._zoom_to * 0.0006)
        if abs(z - self._zoom_to) <= eps:
            self._render_zoom(self._zoom_to, highres=True)
            self._zoom_job = None
            self._last_tick = 0.0
            return
        self._render_zoom(z, highres=False)
        spent_ms = (time.perf_counter() - t_start) * 1000.0
        delay = max(3, int(round(self.ZOOM_FRAME_MS - spent_ms)))
        try:
            self._zoom_job = self.win.after(delay, self._animate_zoom)
        except tk.TclError:
            self._zoom_job = None

    def _target_dims(self, z: float):
        nw = max(2, int(self.w * z + 0.5))
        nh = max(2, int(nw * self.h / self.w + 0.5))
        if nw * nh > self.ZOOM_MAX_PIXELS:
            return None
        return nw, nh

    def _get_anim_scaler(self):
        if self._anim_scaler is None:
            if max(self.w, self.h) <= 1500:
                self._anim_scaler = self._get_full_scaler()
            else:
                # 超大图动画期间用 <=1500px 的缩放源做 HALFTONE 过渡帧（画质依然平滑），
                # 停手后由 _render_zoom(highres=True) 用全分辨率原图输出最终高清帧。
                ratio = 1500.0 / max(self.w, self.h)
                sw, sh = max(2, int(self.w * ratio)), max(2, int(self.h * ratio))
                src = scale_rgb_smooth(self.rgb, self.w, self.h, sw, sh)
                self._anim_scaler = _DibZoomScaler(src, sw, sh)
        return self._anim_scaler

    def _get_full_scaler(self):
        if self._full_scaler is None:
            self._full_scaler = _DibZoomScaler(self.rgb, self.w, self.h)
        return self._full_scaler

    def _close_scalers(self):
        closed_ids = set()
        for attr in ("_anim_scaler", "_full_scaler"):
            sc = getattr(self, attr, None)
            setattr(self, attr, None)
            if sc is not None and id(sc) not in closed_ids:
                closed_ids.add(id(sc))
                try:
                    sc.close()
                except Exception:
                    pass

    def _exit_direct(self):
        """退出自绘显示（仅用于关闭等终止场景；Label 始终保持 pack 与映射，切勿 pack_forget）。"""
        self._direct_active = False
        self._direct_full = False

    def _install_paint_hook(self):
        """子类化 Label 与容器窗口接管绘制，消除缩放时闪黑帧。

        默认流程下 Tk 在窗口改尺寸时会先把 Label 客户区擦成背景黑色（图像为 1×1 占位），
        再由 GDI 补画当前帧，中间态会被 DWM 合成出一帧黑屏。接管后：WM_ERASEBKGND 返回 1
        不擦背景；WM_PAINT 里直接把当前帧 StretchBlt 到 BeginPaint 返回的 DC 上。
        """
        self._native_procs = []
        self._native_old = {}
        label_hwnd = self.label.winfo_id()
        hwnds = [label_hwnd, self.win.winfo_id()]
        try:
            fh = int(self.win.wm_frame(), 16)
        except Exception:
            fh = 0
        if fh and fh not in hwnds:
            hwnds.append(fh)

        def make_proc(is_label: bool, hwnd_key: int):
            def proc(h, msg, wp, lp):
                try:
                    if msg == WM_ERASEBKGND:
                        return 1
                    if msg in (WM_SIZE, WM_MOVE, WM_WINDOWPOSCHANGED):
                        # 贴图窗口的几何由本类通过 SetWindowPos 全权管理；不转发给 Tk 过程，
                        # 避免 Tk 收到 Configure 后调度 Label 重排并以内存缓冲重绘覆盖自绘帧。
                        return 0
                    if msg == WM_PAINT:
                        ps = PAINTSTRUCT()
                        hdc = user32.BeginPaint(h, ctypes.byref(ps))
                        try:
                            if self._direct_active and not self._closed:
                                self._paint_frame(hdc, h)
                        finally:
                            if hdc:
                                user32.EndPaint(h, ctypes.byref(ps))
                        return 0
                except Exception:
                    logging.exception("贴图窗口子类化回调异常")
                old = self._native_old.get(hwnd_key)
                if old:
                    return user32.CallWindowProcW(old, h, msg, wp, lp)
                return user32.DefWindowProcW(h, msg, wp, lp)
            return WNDPROC(proc)

        for hwnd in hwnds:
            cb = make_proc(hwnd == label_hwnd, hwnd)
            self._native_procs.append(cb)
            old = _set_wndproc(c_void(hwnd), GWLP_WNDPROC, ctypes.cast(cb, c_void))
            if old:
                self._native_old[hwnd] = old

    def _paint_frame(self, hdc, hwnd=None):
        """把当前帧（全分辨率或动画缓存源 DIB）以 HALFTONE 拉伸绘制到目标 DC。

        目标尺寸取窗口当前客户区大小：窗口改尺寸后 Windows 立即重发 WM_PAINT 按新尺寸自绘，
        内容不会滞后一帧，也不会在边缘露出底色。
        """
        if not hdc or self._closed:
            return
        try:
            sc = self._get_full_scaler() if self._direct_full else self._get_anim_scaler()
        except Exception:
            logging.exception("贴图自绘取缩放源失败")
            return
        try:
            cw = ch = 0
            if hwnd:
                rc = wt.RECT()
                if user32.GetClientRect(c_void(hwnd), ctypes.byref(rc)):
                    cw, ch = rc.right - rc.left, rc.bottom - rc.top
            if cw <= 0 or ch <= 0:
                _, _, cw, ch = self._applied_rect
            gdi32.SetStretchBltMode(c_void(hdc), HALFTONE_MODE)
            gdi32.SetBrushOrgEx(c_void(hdc), 0, 0, None)
            gdi32.StretchBlt(c_void(hdc), 0, 0, cw, ch, sc.src_dc, 0, 0, sc.w, sc.h, SRCCOPY)
        except Exception:
            logging.exception("贴图自绘 StretchBlt 失败")

    def _invalidate(self):
        """同步重绘贴图窗口（RedrawWindow → 立即 WM_PAINT → 自绘当前帧）。"""
        if self._closed:
            return
        try:
            lh = self.label.winfo_id()
            user32.RedrawWindow(c_void(lh), None, None, RDW_INVALIDATE | RDW_UPDATENOW | RDW_NOERASE)
        except Exception:
            pass

    def _blit_direct(self):
        """兼容旧调用：触发一次立即自绘（不直接 GetDC 画窗口，避免与 Tk 重绘竞争产生闪帧）。"""
        self._invalidate()

    def _schedule_direct_blit(self):
        self._invalidate()

    def _on_label_redraw(self, e=None):
        self._invalidate()
        return None

    def _on_win_expose(self, e=None):
        self._invalidate()

    def _render_zoom(self, z: float, highres: bool = False):
        dims = self._target_dims(z)
        if dims is None:
            return
        nw, nh = dims
        at_one = abs(z - 1.0) < 1e-4
        if at_one:
            z, nw, nh = 1.0, self.w, self.h
        # 固定浮点中心锚点 + 四舍五入：缩放全程中心零游走、不被屏幕边缘夹持拉扯。
        nx = int(math.floor(self._cx - nw / 2.0 + 0.5))
        ny = int(math.floor(self._cy - nh / 2.0 + 0.5))
        rect = (nx, ny, nw, nh)
        if not at_one and not highres:
            try:
                self._get_anim_scaler()
            except Exception:
                logging.exception("贴图动画缩放器初始化失败")
                return
        # 全程保持 WM_PAINT 自绘：动画中间帧用 ≤1500px 缓存源 DIB，收敛帧与 100% 用全分辨率源 DIB。
        # 不切回 PhotoImage、不调用 configure(image)，消除切换时 Tk 擦黑底造成的黑帧闪烁。
        self._direct_active = True
        self._direct_full = bool(highres or at_one)
        self.zoom = z
        self.cur_w, self.cur_h = nw, nh
        self.cur_img = self.base
        self._fx, self._fy = float(nx), float(ny)
        changed = rect != self._applied_rect
        self._applied_rect = rect
        if self._layer_hwnd:
            # 可见输出完全由分层窗口承担：位置/尺寸/像素/透明度在 UpdateLayeredWindow 内
            # 一次提交，DWM 不会看到“新窗口配旧画面”的中间帧。
            # 不可见的 Tk 输入层几何只在收敛帧（highres）与 100% 帧同步：对已分层窗口
            # 做 SetWindowPos 每次可达 10ms+，动画中途逐帧同步会拖慢帧节奏；动画期间
            # 输入层保持起始矩形（放大时旧矩形包含光标、缩小时旧矩形更大），交互不中断。
            if highres or at_one or not changed:
                self._set_frame_rect(nx, ny, nw, nh)
                self._flush_paint()
            self._layer_present(nx, ny, nw, nh, render=True)
        else:
            if changed or win_rect_tuple(self.win) != rect:
                self._set_frame_rect(nx, ny, nw, nh)
                self._flush_paint()
            self._invalidate()

    def _flush_paint(self):
        """同步应用窗口几何变化：SetWindowPos 已立即生效，随后由 _invalidate 同步自绘。"""
        return

    # ---- 动作 ----
    def copy(self):
        ok = copy_rgb_to_clipboard(self.rgb, self.w, self.h, self.png)
        toast(self.app, "已复制到剪贴板" if ok else "复制失败：剪贴板被占用",
              self._applied_rect[0], self._applied_rect[1] - 34)

    def copy_and_close(self):
        self.copy()
        self.close()

    def save(self):
        ok, info = save_png_file(self.png)
        if ok:
            toast(self.app, f"已保存：{info}",
                  self._applied_rect[0], self._applied_rect[1] + self.cur_h + 10, 2200)
        else:
            toast(self.app, f"保存失败：{info}", self._applied_rect[0], self._applied_rect[1] - 34)

    def close(self, defer=False):
        if self._closed:
            return
        self._closed = True
        self._direct_active = False
        self._zoom_job_cancel()
        self._close_scalers()
        if not defer:
            self._destroy_now()
            return
        try:
            self.menu.unpost()
        except tk.TclError:
            pass
        # 不能直接从菜单命令里销毁父窗口：Tk 的弹出菜单还在处理本次
        # 点击，父窗口先销毁会留下一个只有白底的孤儿菜单窗口。
        # 延后到菜单收起、事件回调返回后再销毁。
        try:
            self.win.after(20, self._destroy_now)
        except tk.TclError:
            self._destroy_now()

    def _destroy_now(self):
        self._layer_destroy()
        self._close_scalers()
        if self in self.app.pins:
            self.app.pins.remove(self)
        try:
            self.menu.unpost()
        except tk.TclError:
            pass
        try:
            x, y, w, h = win_rect_tuple(self.win)
        except tk.TclError:
            x = y = w = h = 0
        try:
            self.win.withdraw()
        except tk.TclError:
            pass
        # 还原子类化的窗口过程，避免窗口销毁后仍保留指向回调的旧 WNDPROC
        for hwnd, old in list(getattr(self, "_native_old", {}).items()):
            try:
                if old:
                    _set_wndproc(c_void(hwnd), GWLP_WNDPROC, old)
            except Exception:
                pass
        self._native_old = {}
        self._native_procs = []
        try:
            self.win.update_idletasks()
        except tk.TclError:
            pass
        try:
            self.win.destroy()
        except tk.TclError:
            pass
        # 立即并稍后再强制重绘原区域，清除关窗后停在桌面上的残影
        force_repaint_screen_rect(x, y, w, h)
        if w > 0 and h > 0:
            try:
                self.app.root.after(40, lambda: force_repaint_screen_rect(x, y, w, h))
            except tk.TclError:
                pass


# ==========================================================================
# 框选覆盖层
# ==========================================================================
DIM_TABLE = bytes(int(i * 0.42) for i in range(256))  # 压暗 58%


def _is_cloaked(hwnd) -> bool:
    """UWP 应用常留有已隐藏但仍“可见”的窗口，用 DWM 属性过滤。"""
    if dwmapi is None:
        return False
    try:
        cloaked = wt.DWORD(0)
        res = dwmapi.DwmGetWindowAttribute(hwnd, 14, ctypes.byref(cloaked), ctypes.sizeof(cloaked))
        return res == 0 and cloaked.value != 0
    except Exception:
        return False


def window_rect_at(sx: int, sy: int, own_pid: int):
    """返回屏幕坐标 (sx, sy) 处最上层可见顶层窗口的屏幕矩形 (l, t, r, b)；找不到返回 None。
    按 z 序从顶到底遍历顶层窗口，跳过本进程窗口（覆盖层/放大镜/亮区）、工具窗、
    最小化窗口、不可见窗口与 DWM 隐藏窗口。"""
    hwnd = user32.GetTopWindow(None)
    guard = 0
    while hwnd and guard < 600:
        guard += 1
        if user32.IsWindowVisible(hwnd) and not user32.IsIconic(hwnd):
            pid = wt.DWORD(0)
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            if pid.value != own_pid:
                ex = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
                if not (ex & WS_EX_TOOLWINDOW) and not _is_cloaked(hwnd):
                    r = wt.RECT()
                    if user32.GetWindowRect(hwnd, ctypes.byref(r)):
                        if r.left <= sx < r.right and r.top <= sy < r.bottom:
                            return (r.left, r.top, r.right, r.bottom)
        hwnd = user32.GetWindow(hwnd, GW_HWNDNEXT)
    return None


# ==========================================================================
# 标注工具条矢量图标（Tk Canvas 细线绘制，无外部图片资源）
# ==========================================================================
def _rr_points(x1: float, y1: float, x2: float, y2: float, r: float, steps: int = 5) -> list[float]:
    """生成圆角矩形多边形顶点（顺时针，供 create_polygon 画圆角底板/高亮胶囊）。"""
    r = min(r, (x2 - x1) / 2.0, (y2 - y1) / 2.0)
    pts: list[float] = []
    for cx, cy, start in ((x2 - r, y1 + r, -90), (x2 - r, y2 - r, 0),
                          (x1 + r, y2 - r, 90), (x1 + r, y1 + r, 180)):
        for i in range(steps + 1):
            a = math.radians(start + 90.0 * i / steps)
            pts.extend((cx + r * math.cos(a), cy + r * math.sin(a)))
    return pts


def shift_shape(sh: dict, dx: int, dy: int) -> dict:
    """返回坐标平移后的形状副本（形状坐标以整屏快照为基准，导出时再减选区原点）。"""
    out = dict(sh)
    if "pts" in sh:
        pts = sh["pts"]
        out["pts"] = [v + (dx if i % 2 == 0 else dy) for i, v in enumerate(pts)]
    if "x0" in sh:
        out["x0"] = sh["x0"] + dx
        out["x1"] = sh["x1"] + dx
        out["y0"] = sh["y0"] + dy
        out["y1"] = sh["y1"] + dy
    if "x" in sh:
        out["x"] = sh["x"] + dx
        out["y"] = sh["y"] + dy
    return out


def _rot_pt(px: float, py: float, cx: float, cy: float, deg: float) -> tuple[float, float]:
    a = math.radians(deg)
    ca, sa = math.cos(a), math.sin(a)
    return cx + px * ca - py * sa, cy + px * sa + py * ca


def _tb_icon(cv: tk.Canvas, name: str, cx: float, cy: float, col: str, bg: str) -> None:
    """以 (cx, cy) 为中心画一个约 18px 的细线图标（颜色随状态变化，整体重绘）。"""
    tags = ("tb",)
    w1 = 1.7

    def L(*pts, width=w1, arrow=None, smooth=False):
        kw = dict(fill=col, width=width, capstyle=tk.ROUND, joinstyle=tk.ROUND, tags=tags)
        if arrow:
            kw["arrow"] = arrow
            kw["arrowshape"] = (5.5, 6.5, 3)
        if smooth:
            kw["smooth"] = True
        cv.create_line(*pts, **kw)

    def P(pts, fill="", width=w1):
        cv.create_polygon(*pts, fill=fill, outline=col, width=width, joinstyle=tk.ROUND, tags=tags)

    def O(x1, y1, x2, y2, width=w1, fill=""):
        cv.create_oval(x1, y1, x2, y2, outline=col, fill=fill, width=width, tags=tags)

    if name == "rect":
        cv.create_rectangle(cx - 8, cy - 6, cx + 8, cy + 6, outline=col, width=w1, tags=tags)
    elif name == "ellipse":
        O(cx - 8, cy - 6, cx + 8, cy + 6)
    elif name == "line":
        L(cx - 7.5, cy + 6.0, cx + 7.5, cy - 6.0)
        cv.create_oval(cx - 8.6, cy + 4.9, cx - 6.4, cy + 7.1, fill=col, outline="", tags=tags)
        cv.create_oval(cx + 6.4, cy - 7.1, cx + 8.6, cy - 4.9, fill=col, outline="", tags=tags)
    elif name == "arrow":
        L(cx - 7.5, cy + 5.5, cx + 5.5, cy - 5.5, arrow=tk.LAST)
    elif name == "pen":
        P([cx - 7.2, cy + 7.2, cx - 4.9, cy + 2.1, cx + 4.1, cy - 6.6, cx + 6.6, cy - 4.1, cx - 2.1, cy + 4.9])
        L(cx - 4.9, cy + 2.1, cx - 2.1, cy + 4.9, width=1.3)
    elif name == "marker":
        P([cx - 8, cy + 8, cx - 8, cy + 2.9, cx + 3.1, cy - 8, cx + 8, cy - 2.9, cx - 2.9, cy + 8])
        L(cx - 8, cy + 5.4, cx - 5.4, cy + 8, width=1.3)
    elif name == "mosaic":
        s, g = 6.1, 1.5
        cv.create_rectangle(cx - s - g, cy - s - g, cx - g, cy - g, fill=col, outline=col, width=1, tags=tags)
        cv.create_rectangle(cx + g, cy - s - g, cx + s + g, cy - g, outline=col, width=1.3, tags=tags)
        cv.create_rectangle(cx - s - g, cy + g, cx - g, cy + s + g, outline=col, width=1.3, tags=tags)
        cv.create_rectangle(cx + g, cy + g, cx + s + g, cy + s + g, fill=col, outline=col, width=1, tags=tags)
    elif name == "text":
        L(cx - 7, cy - 7.5, cx + 7, cy - 7.5, width=1.9)
        L(cx, cy - 7.5, cx, cy + 8, width=1.9)
    elif name == "eraser":
        # 斜放的圆角橡皮：圆角矩形轮廓 + 一道分界线
        lw, lh, lr = 15.2, 8.8, 2.2
        rr = _rr_points(-lw / 2, -lh / 2, lw / 2, lh / 2, lr)
        pts = []
        for gx, gy in zip(rr[0::2], rr[1::2]):
            pts.extend(_rot_pt(gx, gy, cx, cy, -45))
        P(pts)
        a = _rot_pt(2.0, -lh / 2, cx, cy, -45)
        b = _rot_pt(2.0, lh / 2, cx, cy, -45)
        L(*a, *b, width=1.3)
    elif name == "undo":
        L(cx + 7, cy + 7.5, cx + 7, cy + 2.2, cx + 5.2, cy - 3.2, cx + 0.6, cy - 5.8, cx - 5.2, cy - 4,
          smooth=True, arrow=tk.LAST)
    elif name == "redo":
        L(cx - 7, cy + 7.5, cx - 7, cy + 2.2, cx - 5.2, cy - 3.2, cx - 0.6, cy - 5.8, cx + 5.2, cy - 4,
          smooth=True, arrow=tk.LAST)
    elif name == "clear":
        L(cx - 7, cy - 5, cx + 7, cy - 5)
        L(cx - 2.6, cy - 5, cx - 2.6, cy - 7.4, cx + 2.6, cy - 7.4, cx + 2.6, cy - 5, width=1.3)
        L(cx - 5.3, cy - 5, cx - 4.3, cy + 7, cx + 4.3, cy + 7, cx + 5.3, cy - 5)
        L(cx - 1.7, cy - 2, cx - 1.7, cy + 4, width=1.3)
        L(cx + 1.7, cy - 2, cx + 1.7, cy + 4, width=1.3)
    elif name == "cancel":
        L(cx - 6.5, cy - 6.5, cx + 6.5, cy + 6.5)
        L(cx + 6.5, cy - 6.5, cx - 6.5, cy + 6.5)
    elif name == "pin":
        hx, hy = cx + 3.0, cy - 3.0
        O(hx - 3.2, hy - 3.2, hx + 3.2, hy + 3.2)
        L(cx + 0.7, cy - 0.7, cx - 1.5, cy + 1.5, width=2.0)
        L(cx - 4.6, cy - 1.8, cx + 1.8, cy + 4.6, width=2.2)
        L(cx - 1.5, cy + 1.5, cx - 7.3, cy + 7.3, width=1.8)
    elif name == "copy":
        cv.create_rectangle(cx - 8, cy - 8, cx + 2.4, cy + 2.4, outline=col, width=w1, tags=tags)
        cv.create_rectangle(cx - 2.4, cy - 2.4, cx + 8, cy + 8, outline=col, width=w1, fill=bg, tags=tags)
    elif name == "save":
        P([cx - 7.5, cy - 7.5, cx + 3.6, cy - 7.5, cx + 7.5, cy - 3.6, cx + 7.5, cy + 7.5, cx - 7.5, cy + 7.5])
        cv.create_rectangle(cx - 3.5, cy - 7.5, cx + 2.4, cy - 2.7, outline=col, width=1.3, tags=tags)
        cv.create_rectangle(cx - 4.2, cy + 1.1, cx + 4.2, cy + 7.5, outline=col, width=1.3, tags=tags)


class ShotOverlay:
    """全屏截图层（Snipaste 风格）。

    阶段一 select：压暗整屏；悬停自动识别鼠标下的顶层窗口并高亮；放大镜实时取色
                   （按 C 复制色值）；拖动框选，松手后进入标注阶段。
    阶段二 annotate：选区定格为亮色编辑画布（矩形/椭圆/箭头/画笔/荧光笔/马赛克/文字/橡皮擦），
                   浅色圆角图标工具条（悬停提示文字名称），支持撤销/重做/清空，
                   图钉=贴图，另有复制 / 保存 / 取消。
    """

    def __init__(self, app: "App"):
        self.app = app
        self.x0, self.y0, self.w, self.h = virtual_screen()
        self.rgb = grab_rgb(self.x0, self.y0, self.w, self.h)
        self.own_pid = os.getpid()
        dim = self.rgb.translate(DIM_TABLE)
        # PPM 直接交给 Tk（免压缩），两张图一次加载完成；框选阶段直接用原图做裁剪显示
        self.bg = tk.PhotoImage(data=rgb_to_ppm(dim, self.w, self.h))
        self.bright = tk.PhotoImage(data=rgb_to_ppm(self.rgb, self.w, self.h))

        self.state = "select"
        self.sel: tuple[int, int, int, int] | None = None          # (x, y, cw, ch)
        self.hover_rect: tuple[int, int, int, int] | None = None   # 画布坐标 (x1, y1, x2, y2)
        self.dragging = False
        self.dirty = False          # 按下后是否真的拖动过
        self.sx = self.sy = 0
        self.last_loupe = 0.0
        self.last_hover = 0.0
        self.last_cursor = (-1, -1)

        # ---- 压暗背景层 ----
        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.geometry(f"{self.w}x{self.h}+{self.x0}+{self.y0}")

        self.canvas = tk.Canvas(
            self.win, width=self.w, height=self.h, bg="#000000",
            highlightthickness=0, bd=0, cursor="crosshair",
        )
        self.canvas.pack(fill="both", expand=True)
        self.canvas.create_image(0, 0, anchor="nw", image=self.bg)
        self.rect = self.canvas.create_rectangle(0, 0, 0, 0, outline=C_ACCENT, width=2, state="hidden")
        self.lbl_bg = self.canvas.create_rectangle(0, 0, 0, 0, fill="#0b1220", outline=C_ACCENT, state="hidden")
        self.lbl = self.canvas.create_text(
            0, 0, anchor="nw", fill="#ffffff",
            font=("Microsoft YaHei UI", 9), text="", state="hidden",
        )
        self._sel_lbl_w = 64
        self._sel_lbl_h = 16
        self.live_sel_rect = None
        self.sel_lbl_win: tk.Toplevel | None = None
        self.sel_lbl_cv: tk.Canvas | None = None
        self._sel_lbl_bg_item = None
        self._sel_lbl_txt_item = None
        self._sel_lbl_font: tkfont.Font | None = None
        self._sel_lbl_text = ""
        self._sel_lbl_pos = None

        # ---- 放大镜 / 取色器 ----
        self.loupe = tk.Toplevel(self.win)
        self.loupe.withdraw()
        self.loupe.overrideredirect(True)
        self.loupe.attributes("-topmost", True)
        self.loupe.configure(bg=C_ACCENT)
        self.loupe_cv = tk.Canvas(
            self.loupe, width=LOUPE_TEXT_W, height=LOUPE_SIZE + LOUPE_INFO_H,
            bg="#0b1220", highlightthickness=0, bd=0,
        )
        self.loupe_cv.pack(padx=1, pady=1)
        self.loupe_img_item = self.loupe_cv.create_image(LOUPE_IMG_X, 0, anchor="nw")
        _half = LOUPE_HALF * LOUPE_CELL + LOUPE_IMG_X
        self.loupe_ret = self.loupe_cv.create_rectangle(
            _half, _half, _half + LOUPE_CELL, _half + LOUPE_CELL,
            outline="#ffffff", width=1,
        )
        self.loupe_txt = self.loupe_cv.create_text(
            4, LOUPE_SIZE + 3, anchor="nw", fill="#ffffff",
            font=("Consolas", 9), text="",
        )
        self.loupe_img = None

        # ---- 亮区预览 / 标注画布：与主画布同一窗口内的子 Canvas（靠窗口裁剪，不重编码图片） ----
        self.live_cv = tk.Canvas(self.win, highlightthickness=0, bd=0, bg="#000000")
        self.live_cv.place_forget()
        # live_cv 用统一分发，覆盖 select/annotate 两阶段：避免阶段切换重复 bind 覆盖或漏绑 press/right
        self.live_cv.bind("<ButtonPress-1>", self._live_press)
        self.live_cv.bind("<B1-Motion>", self._live_drag)
        self.live_cv.bind("<ButtonRelease-1>", self._live_release)
        self.live_cv.bind("<Double-Button-1>", self._live_dblclick)
        self.live_cv.bind("<Button-3>", self._live_right)
        self.live_cv.bind("<Motion>", self._live_hover)
        self.live_mode = ""
        self._closing = False
        self._all_binds: list[tuple[str, str]] = []
        self._hover_job = None
        self.live_bg_item = None
        self.live_img = None
        self.crop_img = None

        # ---- 标注状态 ----
        self.tool = "rect"
        self.color = ANN_COLORS[0]
        self.shapes: list[dict] = []
        self.undo_stack: list[list[dict]] = []
        self.redo_stack: list[list[dict]] = []
        self._cur_shape: dict | None = None
        self._cur_item = None
        self.toolbar: tk.Toplevel | None = None
        self.tb_cv: tk.Canvas | None = None
        self.tb_w = self.tb_h = 0
        # 命中区：(x0, y0, x1, y1, kind, id, label)，kind ∈ tool / color / action
        self._tb_hits: list[tuple[float, float, float, float, str, str, str]] = []
        self._tb_seps: list[float] = []
        self._tb_hover: tuple[str, str] | None = None
        self._tb_tip_job = None
        self._tip: tk.Toplevel | None = None
        self._transparent_ok = False
        self._text_entry: tk.Entry | None = None
        self._erasing = False
        self._eraser_cur = None
        self._resizing: str | None = None                     # 正在拖动的选区手柄（n/s/e/w/ne/nw/se/sw）
        self._rs_start: tuple[int, int, int, int] | None = None  # 拖动开始时的选区边界 (x0,y0,x1,y1)
        self._hover_handle: str | None = None
        self._cursor_now = ""
        self._moving = False                                  # 正在整体移动选区
        self._mv_start: tuple[int, int] | None = None         # 移动开始时的鼠标屏幕坐标
        self._mv_sel: tuple[int, int, int, int] | None = None  # 移动开始时的选区 (x,y,w,h)
        self._space_down = False                              # 按住空格可在选区内任意位置拖动移动选区

        c = self.canvas
        c.bind("<Motion>", self._on_hover)
        c.bind("<ButtonPress-1>", self._on_press)
        c.bind("<B1-Motion>", self._on_drag)
        c.bind("<ButtonRelease-1>", self._on_release)
        c.bind("<Button-3>", self._on_right)
        # 全局按键走 bind_all（焦点落到亮区画布或工具条按钮上也能响应），并记录 funcid 以便精确释放。
        # 不用 add="+"：叠加绑定后只 unbind 脚本不 deletecommand，会把每张全屏 PhotoImage 永久留在内存里（GDI 泄漏）。
        r = app.root
        for seq, cb in (
            ("<KeyPress-c>", self._on_copy_color),
            ("<KeyPress-C>", self._on_copy_color),
            ("<Escape>", self._key_escape),
            ("<Return>", self._key_return),
            ("<KP_Enter>", self._key_return),
            ("<Control-z>", self._key_undo),
            ("<Control-y>", self._key_redo),
            ("<Control-Z>", self._key_redo),
            ("<KeyPress-space>", self._key_space_down),
            ("<KeyRelease-space>", self._key_space_up),
        ):
            fid = r.bind_all(seq, cb)
            self._all_binds.append((seq, fid))

        self.win.deiconify()
        self.win.update_idletasks()
        self.win.lift()
        self.win.focus_force()
        activate_top_window(self.win.winfo_id())
        # 初始就计算一次鼠标下的悬停窗口：用户打开截图后不移动鼠标直接点击也能选中窗口
        self.win.after(20, self._hover_initial)
        # 注意：不能对 win 调用 grab_set()，否则同进程的 Tk 子窗口（标注/工具条）收不到鼠标事件

    # ==================================================================
    # 阶段一：悬停检测 / 放大镜取色 / 框选
    # ==================================================================
    def _ev_xy(self, e) -> tuple[int, int]:
        """把鼠标事件换算为主画布坐标（无论事件落在主画布还是 live_cv 子画布上）。"""
        try:
            x = int(e.x_root) - self.x0
            y = int(e.y_root) - self.y0
        except AttributeError:
            x, y = int(e.x), int(e.y)
        return max(0, min(self.w - 1, x)), max(0, min(self.h - 1, y))

    def _hover_initial(self):
        if self.state == "select" and not self.dragging:
            px, py = self.win.winfo_pointerxy()
            self._compute_hover(px - self.x0, py - self.y0)

    def _hover_settle(self):
        self._hover_job = None
        if self.state == "select" and not self.dragging:
            px, py = self.win.winfo_pointerxy()
            self._compute_hover(px - self.x0, py - self.y0)

    def _compute_hover(self, x: int, y: int):
        wr = window_rect_at(self.x0 + x, self.y0 + y, self.own_pid)
        if wr:
            l, t, r, b = wr
            hx1, hy1 = max(0, l - self.x0), max(0, t - self.y0)
            hx2, hy2 = min(self.w, r - self.x0), min(self.h, b - self.y0)
            self.hover_rect = (hx1, hy1, hx2, hy2) if hx2 - hx1 > 2 and hy2 - hy1 > 2 else None
        else:
            self.hover_rect = None
        if self.hover_rect:
            self._show_sel(*self.hover_rect, dashed=True)
        else:
            self._hide_sel()

    def _on_hover(self, e):
        if self.dragging or self.state != "select":
            return
        x, y = self._ev_xy(e)
        now = time.time()
        # 鼠标移动中 30ms 节流更新悬停框；停止移动后 40ms 兜底刷新一次，避免最终悬停框停在路径中途
        if now - self.last_hover >= 0.03:
            self.last_hover = now
            self._compute_hover(x, y)
            self.last_cursor = (x, y)
        if self._hover_job is None:
            try:
                self._hover_job = self.win.after(40, self._hover_settle)
            except tk.TclError:
                self._hover_job = None

        self._update_loupe(x, y)

    def _update_loupe(self, x: int, y: int):
        rgb = self.rgb
        w, h = self.w, self.h
        cell = LOUPE_CELL
        half = LOUPE_HALF
        view = LOUPE_VIEW
        vw, vh = min(view, w), min(view, h)
        fx0 = max(0, min(w - vw, x - half))
        fy0 = max(0, min(h - vh, y - half))
        try:
            dst = tk.PhotoImage()
            self.app.root.tk.call(dst, "copy", self.bright, "-from",
                                  fx0, fy0, fx0 + vw, fy0 + vh, "-zoom", cell, cell)
            self.loupe_img = dst
            self.loupe_cv.itemconfigure(self.loupe_img_item, image=self.loupe_img)
        except tk.TclError:
            return
        # 中心取色小框按光标在放大区里的实际位置移动
        cx, cy = (x - fx0) * cell, (y - fy0) * cell
        self.loupe_cv.coords(self.loupe_img_item, LOUPE_IMG_X, 0)
        self.loupe_cv.coords(self.loupe_ret, cx + LOUPE_IMG_X, cy, cx + LOUPE_IMG_X + cell, cy + cell)
        i = (y * w + x) * 3
        r, g, b = rgb[i], rgb[i + 1], rgb[i + 2]
        self.loupe_cv.itemconfigure(self.loupe_txt, text=f"#{r:02X}{g:02X}{b:02X} ({r},{g},{b})")
        # 定位：默认在光标右下，贴近屏幕边缘时翻到另一侧
        lw, lh = LOUPE_TEXT_W + 2, LOUPE_SIZE + LOUPE_INFO_H + 2
        px = self.x0 + x + 26
        py = self.y0 + y + 26
        if px + lw > self.x0 + self.w:
            px = self.x0 + x - lw - 14
        if py + lh > self.y0 + self.h:
            py = self.y0 + y - lh - 14
        px = max(self.x0, px)
        py = max(self.y0, py)
        self.loupe.geometry(f"+{px}+{py}")
        if not self.loupe.winfo_viewable():
            self.loupe.deiconify()
            self.loupe.lift()

    def _hide_loupe(self):
        try:
            self.loupe.withdraw()
        except tk.TclError:
            pass

    def _on_copy_color(self, e=None):
        if self.state != "select":
            return "break"
        px, py = self.win.winfo_pointerxy()
        x = max(0, min(self.w - 1, px - self.x0))
        y = max(0, min(self.h - 1, py - self.y0))
        i = (y * self.w + x) * 3
        r, g, b = self.rgb[i], self.rgb[i + 1], self.rgb[i + 2]
        hexv = f"#{r:02X}{g:02X}{b:02X}"
        if copy_text_to_clipboard(hexv):
            toast(self.app, f"已复制颜色 {hexv}（RGB {r},{g},{b}）", px + 16, py + 20, 1200)
        return "break"

    def _on_press(self, e):
        if self.state != "select":
            return
        self.sx, self.sy = self._ev_xy(e)
        if self._hover_job is not None:
            try:
                self.win.after_cancel(self._hover_job)
            except tk.TclError:
                pass
            self._hover_job = None
        self.dragging = True
        self.dirty = False
        self._hide_loupe()
        self._hide_live_preview()
        if self.hover_rect:
            self._show_sel(*self.hover_rect, dashed=False)
        else:
            self._hide_sel()

    def _on_drag(self, e):
        if not self.dragging or self.state != "select":
            return
        x, y = self._ev_xy(e)
        if abs(x - self.sx) >= 4 or abs(y - self.sy) >= 4:
            self.dirty = True
        if not self.dirty:
            return
        x1, x2 = sorted((self.sx, x))
        y1, y2 = sorted((self.sy, y))
        self._show_sel(x1, y1, x2 + 1, y2 + 1)
        self._show_live_preview(x1, y1, x2 - x1 + 1, y2 - y1 + 1)

    def _on_release(self, e):
        if not self.dragging or self.state != "select":
            return
        self.dragging = False
        if not self.dirty:
            # 没拖动：鼠标下有窗口则整窗选中，否则视为取消
            if self.hover_rect:
                x1, y1, x2, y2 = self.hover_rect
                self._enter_annotate(x1, y1, x2 - x1, y2 - y1)
            else:
                self._close()
            return
        x, y = self._ev_xy(e)
        x1, x2 = sorted((self.sx, x))
        y1, y2 = sorted((self.sy, y))
        cw, ch = x2 - x1 + 1, y2 - y1 + 1
        # 已确认拖动后，1~3px 的窄长条选区也正常进入标注，不再误判为取消整个截图
        self._enter_annotate(x1, y1, cw, ch)

    def _on_right(self, e=None):
        if self.state == "select":
            self._close()
        elif self.state == "annotate":
            self._back_to_select()
        return "break"

    # ---- live_cv 统一事件分发（同时支持 select 与 annotate） ----
    def _live_press(self, e):
        if self.state == "select":
            return self._on_press(e)
        if self.state == "annotate":
            return self._ann_press(e)
        return None

    def _live_drag(self, e):
        if self.state == "select":
            return self._on_drag(e)
        if self.state == "annotate":
            return self._ann_drag(e)
        return None

    def _live_release(self, e):
        if self.state == "select":
            return self._on_release(e)
        if self.state == "annotate":
            return self._ann_release(e)
        return None

    def _live_dblclick(self, e):
        if self.state == "annotate":
            if (self._move_grip_at(e.x, e.y) is not None
                    or self._handle_at(e.x, e.y) is not None):
                return "break"  # 双击落在选区边框/手柄/移动柄上是在调范围，不当作“贴图”
            self._finish("pin")
            return "break"
        return None

    def _live_right(self, e=None):
        return self._on_right(e)

    def _live_hover(self, e):
        if self.state == "select":
            self._on_hover(e)
        elif self.state == "annotate" and self._cur_shape is None and not self._moving:
            if self._resizing is not None:
                return
            # 标注阶段：靠近选区边框/四角时切换为缩放光标；靠近顶部移动柄或按住空格时显示移动光标
            if self._space_down or self._move_grip_at(e.x, e.y) is not None:
                h = None
                cur = "fleur"
            else:
                h = self._handle_at(e.x, e.y)
                cur = _RESIZE_CURSORS[h] if h else self._tool_cursor()
            if h != self._hover_handle or cur != self._cursor_now:
                self._hover_handle = h
                self._set_cv_cursor(cur)

    def _keep_toolbar_top(self):
        """防止点击画布后 Windows 把主全屏窗口提到工具条之上，导致工具条消失/点不到。
        已经是 topmost 时不再重复设置属性：对 -transparentcolor 分层窗口反复重设 topmost
        会触发整窗重绘，表现出来就是工具条一闪一闪。"""
        tb = self.toolbar
        if tb is None or self.state != "annotate":
            return
        try:
            if tb.winfo_exists():
                if not int(tb.attributes("-topmost") or 0):
                    tb.attributes("-topmost", True)
                tb.lift(self.win)
        except tk.TclError:
            pass

    # ---- 选区绘制 ----
    def _show_sel(self, x1, y1, x2, y2, dashed=False):
        c = self.canvas
        c.itemconfigure(self.rect, state="normal", dash="4 3" if dashed else "")
        c.itemconfigure(self.lbl_bg, state="normal")
        c.itemconfigure(self.lbl, state="normal")
        c.coords(self.rect, x1, y1, x2, y2)
        cw, ch = x2 - x1, y2 - y1
        c.itemconfigure(self.lbl, text=f"{cw} × {ch}")
        bb = c.bbox(self.lbl)
        tw = (bb[2] - bb[0]) if bb else 64
        th = (bb[3] - bb[1]) if bb else 16
        self._sel_lbl_w, self._sel_lbl_h = tw, th
        lx = min(x1, max(0, self.w - tw - 12))
        ly = y1 - th - 10 if y1 > th + 14 else y1 + 4
        c.coords(self.lbl, lx + 6, ly + 3)
        c.coords(self.lbl_bg, lx, ly, lx + tw + 12, ly + th + 6)

    def _ensure_sel_label(self):
        """创建独立的尺寸标签小窗，移动选区时与亮区画布同帧移动。"""
        if self.sel_lbl_win is not None:
            return
        win = tk.Toplevel(self.win)
        win.withdraw()
        win.overrideredirect(True)
        win.attributes("-topmost", True)
        win.configure(bg="#0b1220")
        cv = tk.Canvas(win, bg="#0b1220", highlightthickness=0, bd=0)
        cv.pack(fill="both", expand=True)
        bg_item = cv.create_rectangle(0, 0, 1, 1, fill="#0b1220", outline=C_ACCENT)
        txt_item = cv.create_text(6, 3, anchor="nw", fill="#ffffff",
                                  font=("Microsoft YaHei UI", 9), text="")
        self.sel_lbl_win = win
        self.sel_lbl_cv = cv
        self._sel_lbl_bg_item = bg_item
        self._sel_lbl_txt_item = txt_item
        self._sel_lbl_font = tkfont.Font(root=self.win, family="Microsoft YaHei UI", size=9)
        self._sel_lbl_text = ""
        self._sel_lbl_pos = None

    def _draw_sel_label(self, x1: int, y1: int, cw: int, ch: int, flush: bool = False):
        """更新尺寸标签内容与位置；拖动过程只移动窗口，不触发 Tk 空闲重绘。"""
        win = self.sel_lbl_win
        if win is None:
            return
        text = f"{cw} × {ch}"
        size_changed = text != self._sel_lbl_text
        if size_changed:
            self._sel_lbl_text = text
            f = self._sel_lbl_font
            tw = max(1, f.measure(text))
            th = max(1, f.metrics("linespace"))
            w, h = tw + 12, th + 6
            self._sel_lbl_w, self._sel_lbl_h = w, h
            try:
                cv = self.sel_lbl_cv
                cv.configure(width=w, height=h)
                cv.coords(self._sel_lbl_bg_item, 0, 0, w - 1, h - 1)
                cv.itemconfigure(self._sel_lbl_txt_item, text=text)
                cv.coords(self._sel_lbl_txt_item, 6, 3)
            except tk.TclError:
                pass
        w = self._sel_lbl_w or 64
        h = self._sel_lbl_h or 22
        th_txt = max(1, h - 6)
        lx = min(x1, max(0, self.w - w))
        ly = y1 - th_txt - 10 if y1 > th_txt + 14 else y1 + 4
        sx, sy = self.x0 + lx, self.y0 + ly
        self._sel_lbl_pos = (sx, sy, w, h)
        try:
            if win.state() == "withdrawn":
                win.deiconify()
        except tk.TclError:
            pass
        if flush:
            try:
                win.geometry(f"{w}x{h}+{sx}+{sy}")
                win.update_idletasks()
            except tk.TclError:
                pass
            return
        if size_changed:
            try:
                win.geometry(f"{w}x{h}+{sx}+{sy}")
            except tk.TclError:
                pass
            self._move_toplevel_sync(win, sx, sy, w, h)
        else:
            self._move_toplevel_sync(win, sx, sy)

    @staticmethod
    def _move_toplevel_sync(win, x: int, y: int, w: int | None = None, h: int | None = None):
        """用 Win32 同步移动顶层窗口，不经过 Tk 空闲队列，避免多窗口跟随不同步。"""
        try:
            frame = int(win.wm_frame(), 16)
        except Exception:
            try:
                frame = win.winfo_id()
            except tk.TclError:
                return
        flags = SWP_NOZORDER | SWP_NOACTIVATE
        if w is None or h is None:
            flags |= SWP_NOSIZE
        try:
            user32.SetWindowPos(
                c_void(frame), None, int(x), int(y),
                int(w) if w is not None else 0,
                int(h) if h is not None else 0,
                flags,
            )
        except Exception:
            pass

    def _raise_live_chrome(self):
        """保证亮区画布上的选区边框与手柄始终压在标注图形之上。"""
        cv = self.live_cv
        try:
            if self.live_sel_rect is not None:
                cv.tag_raise(self.live_sel_rect)
            cv.tag_raise("handle")
        except tk.TclError:
            pass

    def _hide_sel(self):
        for item in (self.rect, self.lbl_bg, self.lbl):
            self.canvas.itemconfigure(item, state="hidden")

    def _hide_live_preview(self):
        try:
            self.live_cv.place_forget()
        except tk.TclError:
            pass

    def _show_live_preview(self, x1, y1, cw, ch):
        """框选亮区预览：直接复用启动时加载的全屏原图，子 Canvas 靠窗口边界裁剪出选区。
        不做逐帧裁剪/PNG 重编码，移动和缩放跟手且不会出现白块或跳帧。"""
        cv = self.live_cv
        if self.live_mode != "select" or self.live_bg_item is None:
            cv.delete("all")
            self.live_bg_item = cv.create_image(0, 0, anchor="nw", image=self.bright)
            self.live_img = self.bright
            self.live_mode = "select"
        cv.coords(self.live_bg_item, -x1, -y1)
        cv.place(x=x1, y=y1, width=cw, height=ch)
        tk.Misc.tkraise(cv)  # Canvas 重写了 tkraise/lift 为画布 item 置顶，控件置顶要调用 Misc 版本

    # ==================================================================
    # 阶段二：标注
    # ==================================================================
    def _enter_annotate(self, x1: int, y1: int, cw: int, ch: int):
        self.state = "annotate"
        self.sel = (x1, y1, cw, ch)
        self._hide_loupe()
        self._hide_sel()
        self.shapes = []
        self.undo_stack = []
        self.redo_stack = []
        self._cur_shape = None
        self._cur_item = None
        self._text_entry = None
        self._erasing = False
        self._resizing = None
        self._rs_start = None
        self._hover_handle = None
        self._moving = False
        self._mv_start = None
        self._mv_sel = None
        self._space_down = False

        # 亮区预览转为标注画布：底图仍是全屏原图（只换视口偏移 -x1,-y1），
        # 调整选区时只需改画布位置/尺寸与底图偏移，不用重新编码图片；底图 item 永不删除
        cv = self.live_cv
        cv.delete("all")
        self.crop_img = None
        self.live_img = self.bright
        self.live_bg_item = cv.create_image(0, 0, anchor="nw", image=self.bright)
        self.live_sel_rect = cv.create_rectangle(
            0, 0, max(1, cw - 1), max(1, ch - 1),
            outline=C_ACCENT, width=2, tags=("sel_border",),
        )
        self.live_mode = "annotate"
        self._cursor_now = "crosshair"
        cv.configure(cursor="crosshair")
        cv.place(x=x1, y=y1, width=cw, height=ch)
        tk.Misc.tkraise(cv)
        self._redraw_ann()
        self._draw_handles()
        self._ensure_sel_label()
        self._draw_sel_label(x1, y1, cw, ch, flush=True)
        try:
            self.sel_lbl_win.lift(self.win)
        except tk.TclError:
            pass

        self._build_toolbar(x1, y1, cw, ch)
        self._keep_toolbar_top()
        self.win.after_idle(self._keep_toolbar_top)
        self.win.after(40, self._keep_toolbar_top)

    def _build_toolbar(self, x1: int, y1: int, cw: int, ch: int):
        """构建浅色圆角图标工具条（Canvas 自绘细线图标 + 悬停/选中态 + 悬停提示）。"""
        if self.toolbar is not None:
            try:
                self.toolbar.destroy()
            except tk.TclError:
                pass
        self._tip = None
        self._tb_hover = None
        self._tb_tip_job = None
        self._tb_req = None       # 最近一次发出的工具条几何位置 (sx, sy)
        self._tb_applied = None   # 最近一次已同步落地的工具条几何位置
        tb = tk.Toplevel(self.win)
        tb.overrideredirect(True)
        tb.attributes("-topmost", True)
        self.toolbar = tb
        # 透明色键把圆角外的四角抠空；若当前 Tk 不支持则退化为直角浅色条
        try:
            tb.configure(bg=TB_KEY)
            tb.attributes("-transparentcolor", TB_KEY)
            self._transparent_ok = True
        except tk.TclError:
            self._transparent_ok = False
            tb.configure(bg=TB_BORDER)
        cv = tk.Canvas(tb, bg=TB_KEY if self._transparent_ok else TB_BORDER,
                       highlightthickness=0, bd=0, cursor="arrow")
        cv.pack()
        self.tb_cv = cv
        self._compute_tb_layout()
        cv.configure(width=self.tb_w, height=self.tb_h)
        self._redraw_toolbar()
        cv.bind("<ButtonPress-1>", self._tb_click)
        cv.bind("<Motion>", self._tb_motion)
        cv.bind("<Leave>", self._tb_leave)

        tb.deiconify()
        self._place_toolbar()
        tb.lift(self.win)
        self.win.after_idle(self._keep_toolbar_top)
        self.win.after(40, self._keep_toolbar_top)

    def _place_toolbar(self, flush: bool = True):
        """按当前选区把工具条摆到选区下方（放不下翻到上方，并夹在屏幕内）。

        flush=False 用于拖拽调整选区时的逐帧跟随：只发几何请求（位置未变不发），由事件循环
        空闲时自然生效；不再逐帧 update_idletasks / 重设 topmost / lift，避免透明分层窗口
        被强制同步重绘而闪烁。
        flush=True 用于创建与松手收尾：立即把几何请求落地，防止后续 lift 丢掉未应用的请求。
        """
        tb = self.toolbar
        if tb is None or self.sel is None:
            return
        x1, y1, cw, ch = self.sel
        tw, th = self.tb_w, self.tb_h
        sx = self.x0 + x1
        sy = self.y0 + y1 + ch + 8
        if sy + th > self.y0 + self.h - 4:
            sy = self.y0 + y1 - th - 8
        sx = max(self.x0 + 4, min(sx, self.x0 + self.w - tw - 4))
        sy = max(self.y0 + 4, sy)
        pos = (sx, sy)
        if not flush:
            if pos == self._tb_req:
                return
            # 逐帧只做一次 Win32 同步移动，不把几何请求塞进 Tk 空闲队列；
            # 透明分层窗口内容不变，移动时不会触发重绘闪烁。
            self._move_toplevel_sync(tb, sx, sy)
            self._tb_req = pos
            return
        if pos == self._tb_applied and pos == self._tb_req:
            return
        try:
            tb.geometry(f"{tw}x{th}+{sx}+{sy}")
            # 必须立即刷新生效：Tk 的 wm geometry 是空闲任务，随后 _keep_toolbar_top 里的
            # lift()/attributes() 会把尚未应用的几何请求丢掉，工具条就不会跟着选区移动
            tb.update_idletasks()
            self._tb_req = pos
            self._tb_applied = pos
        except tk.TclError:
            pass

    def _compute_tb_layout(self):
        """按 工具 | 颜色 | 操作 三组计算命中区与整条宽度。"""
        pad, btn, gap, sep, dot, dgap = 7, 30, 2, 11, 16, 3
        h = TB_H
        self._tb_hits = []
        self._tb_seps = []
        x = pad
        for tid, label in ANN_TOOLS:
            self._tb_hits.append((x, (h - btn) / 2.0, x + btn, (h + btn) / 2.0, "tool", tid, label))
            x += btn + gap
        x = x - gap + 3
        self._tb_seps.append(x + sep / 2.0)
        x += sep
        for col in ANN_COLORS:
            self._tb_hits.append((x, (h - dot) / 2.0, x + dot, (h + dot) / 2.0, "color", col,
                                  ANN_COLOR_NAMES.get(col, col)))
            x += dot + dgap
        x = x - dgap + 3
        self._tb_seps.append(x + sep / 2.0)
        x += sep
        for aid, label in ANN_ACTIONS:
            self._tb_hits.append((x, (h - btn) / 2.0, x + btn, (h + btn) / 2.0, "action", aid, label))
            x += btn + gap
        self.tb_w = int(x - gap + pad)
        self.tb_h = h

    def _redraw_toolbar(self):
        """整条重绘：圆角底板 + 分隔线 + 各按钮（选中/悬停/禁用态）。"""
        cv = self.tb_cv
        if cv is None:
            return
        try:
            cv.delete("all")
            w, h = self.tb_w, self.tb_h
            cv.create_polygon(_rr_points(1, 1, w - 1, h - 1, 9),
                              fill=TB_BG, outline=TB_BORDER, width=1, tags=("tb",))
            for sx in self._tb_seps:
                cv.create_line(sx, 10, sx, h - 10, fill=TB_SEP, width=1, tags=("tb",))
            hover = self._tb_hover
            for x0, y0, x1, y1, kind, sid, _label in self._tb_hits:
                cx, cy = (x0 + x1) / 2.0, (y0 + y1) / 2.0
                on_hover = hover == (kind, sid)
                if kind == "tool":
                    active = sid == self.tool
                    if active:
                        cv.create_polygon(_rr_points(x0, y0, x1, y1, 6), fill=TB_PILL_ACT,
                                          outline="", tags=("tb",))
                    elif on_hover:
                        cv.create_polygon(_rr_points(x0, y0, x1, y1, 6), fill=TB_PILL_HOVER,
                                          outline="", tags=("tb",))
                    _tb_icon(cv, sid, cx, cy, TB_ICON_ACT if active else TB_ICON,
                             TB_PILL_ACT if active else TB_BG)
                elif kind == "color":
                    # 取整像素同心绘制：色点保持 13px 实心圆，选中态改为在色点内部画一圈对比色圆环
                    # （外圈对比色实心 r=4 + 内圈色点本色 r=2 挖空），不再在色点外面套蓝环
                    ci, cj = int(round(cx)), int(round(cy))
                    r = 6
                    edge = "#AEB4BE" if sid.lower() in ("#ffffff", "#fadb14") else sid
                    cv.create_oval(ci - r, cj - r, ci + r, cj + r, fill=sid,
                                   outline=edge, width=1, tags=("tb",))
                    if sid == self.color:
                        ring_col = _ring_contrast(sid)
                        cv.create_oval(ci - 4, cj - 4, ci + 4, cj + 4,
                                       fill=ring_col, outline="", tags=("tb",))
                        cv.create_oval(ci - 2, cj - 2, ci + 2, cj + 2,
                                       fill=sid, outline="", tags=("tb",))
                    elif on_hover:
                        cv.create_oval(ci - 9, cj - 9, ci + 9, cj + 9,
                                       outline=TB_ICON_DIS, width=1, tags=("tb",))
                else:
                    disabled = ((sid == "undo" and not self.undo_stack)
                                or (sid == "redo" and not self.redo_stack))
                    ibg = TB_BG
                    if on_hover and not disabled:
                        cv.create_polygon(_rr_points(x0, y0, x1, y1, 6), fill=TB_PILL_HOVER,
                                          outline="", tags=("tb",))
                        ibg = TB_PILL_HOVER
                    col = TB_ICON_DIS if disabled else (TB_PILL_ACT if sid == "pin" else TB_ICON)
                    _tb_icon(cv, sid, cx, cy, col, ibg)
        except tk.TclError:
            pass

    def _tb_hit_at(self, x, y):
        for x0, y0, x1, y1, kind, sid, label in self._tb_hits:
            if x0 <= x <= x1 and y0 <= y <= y1:
                return kind, sid, label
        return None

    def _tb_motion(self, e):
        hit = self._tb_hit_at(e.x, e.y)
        key = (hit[0], hit[1]) if hit else None
        if key == self._tb_hover:
            return
        self._tb_hover = key
        self._redraw_toolbar()
        self._hide_tip()
        if hit and self.toolbar is not None:
            try:
                self._tb_tip_job = self.toolbar.after(
                    450, lambda k=key, t=hit[2], bx=e.x: self._show_tip(k, t, bx))
            except tk.TclError:
                self._tb_tip_job = None

    def _tb_leave(self, e=None):
        if self._tb_hover is not None:
            self._tb_hover = None
            self._redraw_toolbar()
        self._hide_tip()

    def _show_tip(self, key, text, bx):
        """鼠标在图标上停留后弹出的小提示（图标本身不写文字）。"""
        self._tb_tip_job = None
        tb = self.toolbar
        if tb is None or self._tb_hover != key:
            return
        try:
            old = self._tip
            if old is not None:
                old.destroy()
            tip = tk.Toplevel(tb)
            tip.overrideredirect(True)
            tip.attributes("-topmost", True)
            tip.configure(bg="#2B2F36")
            tk.Label(tip, text=text, font=(ANN_FONT_FACE, 9), fg="#FFFFFF",
                     bg="#2B2F36", padx=7, pady=2).pack()
            tip.update_idletasks()
            tx = tb.winfo_x() + bx - tip.winfo_reqwidth() // 2
            ty = tb.winfo_y() - tip.winfo_reqheight() - 6
            tip.geometry(f"+{tx}+{ty}")
            self._tip = tip
        except tk.TclError:
            self._tip = None

    def _hide_tip(self):
        job, self._tb_tip_job = self._tb_tip_job, None
        if job is not None and self.toolbar is not None:
            try:
                self.toolbar.after_cancel(job)
            except tk.TclError:
                pass
        tip, self._tip = self._tip, None
        if tip is not None:
            try:
                tip.destroy()
            except tk.TclError:
                pass

    def _tb_click(self, e):
        self._hide_tip()
        hit = self._tb_hit_at(e.x, e.y)
        if not hit:
            return "break"
        kind, sid, _label = hit
        if kind == "tool":
            self._set_tool(sid)
        elif kind == "color":
            self._set_color(sid)
        elif sid == "undo":
            self._undo()
        elif sid == "redo":
            self._redo()
        elif sid == "clear":
            self._clear()
        elif sid == "cancel":
            self._finish("cancel")
        elif sid == "pin":
            self._finish("pin")
        elif sid == "copy":
            self._finish("copy")
        elif sid == "save":
            self._finish("save")
        return "break"

    def _set_tool(self, tid: str):
        self.tool = tid
        self._hover_handle = None
        self._hide_tip()
        self._redraw_toolbar()
        if self.state == "annotate":
            self._set_cv_cursor(self._tool_cursor())

    def _set_color(self, col: str):
        self.color = col
        self._hide_tip()
        self._redraw_toolbar()

    # ---- 在亮区画布上绘制标注（矢量实时预览；坐标一律按整屏快照基准存） ----
    def _ann_press(self, e):
        if self.state != "annotate" or self.sel is None:
            return
        x = max(0, min(self.sel[2] - 1, e.x))
        y = max(0, min(self.sel[3] - 1, e.y))
        # 按住空格或落在顶部移动柄上：整体移动截屏框，不绘制标注也不改变大小
        if self._space_down or self._move_grip_at(x, y) is not None:
            self._cancel_text_entry()
            self._cur_shape = None
            self._start_move(e)
            return
        # 先判断是否按在选区边框/四角手柄上：是则进入“调整截屏范围”模式。
        # 该模式不改动工具条的置顶/焦点（逐帧重设会导致工具条闪烁）
        h = self._handle_at(x, y)
        if h is not None:
            self._cancel_text_entry()
            self._cur_shape = None
            self._resizing = h
            X0, Y0, cw, ch = self.sel
            self._rs_start = (X0, Y0, X0 + cw, Y0 + ch)
            return
        self._keep_toolbar_top()
        tool = self.tool
        cv = self.live_cv
        ox, oy = self.sel[0], self.sel[1]
        sx, sy = x + ox, y + oy
        if tool == "text":
            self._commit_text_entry()
            self._start_text_entry(x, y)
            return
        self._cancel_text_entry()
        if tool == "eraser":
            self._cur_shape = None
            self._erasing = False
            self._eraser_cur = cv.create_oval(
                x - ANN_ERASER_R, y - ANN_ERASER_R, x + ANN_ERASER_R, y + ANN_ERASER_R,
                outline="#6B7280", dash=(3, 2), width=1, tags=("ann_tmp",))
            self._erase_at(sx, sy)
            if self._erasing:
                self._redraw_toolbar()
            return
        if tool in ("rect", "ellipse", "mosaic"):
            if tool == "rect":
                item = cv.create_rectangle(x, y, x, y, outline=self.color,
                                           width=ANN_WIDTH["rect"], tags=("ann",))
            elif tool == "ellipse":
                item = cv.create_oval(x, y, x, y, outline=self.color,
                                      width=ANN_WIDTH["ellipse"], tags=("ann",))
            else:
                item = cv.create_rectangle(x, y, x, y, outline="#ffffff", dash=(3, 2),
                                           width=1, fill="#101010", stipple="gray50", tags=("ann",))
            shape = {"tool": tool, "color": self.color, "width": ANN_WIDTH.get(tool, 3),
                     "x0": sx, "y0": sy, "x1": sx, "y1": sy}
        elif tool == "line":
            item = cv.create_line(x, y, x, y, fill=self.color, width=ANN_WIDTH["line"],
                                  capstyle=tk.ROUND, tags=("ann",))
            shape = {"tool": tool, "color": self.color, "width": ANN_WIDTH["line"],
                     "x0": sx, "y0": sy, "x1": sx, "y1": sy}
        elif tool == "arrow":
            item = cv.create_line(x, y, x, y, fill=self.color, width=ANN_WIDTH["arrow"],
                                  arrow=tk.LAST, arrowshape=(10, 12, 4), tags=("ann",))
            shape = {"tool": tool, "color": self.color, "width": ANN_WIDTH["arrow"],
                     "x0": sx, "y0": sy, "x1": sx, "y1": sy}
        else:  # pen / marker
            th = ANN_WIDTH[tool]
            item = cv.create_line(
                x, y, x, y, fill=self.color, width=th,
                capstyle=tk.ROUND, joinstyle=tk.ROUND,
                stipple="gray50" if tool == "marker" else "", tags=("ann",),
            )
            shape = {"tool": tool, "color": self.color, "width": th, "pts": [sx, sy]}
        self._cur_item = item
        self._cur_shape = shape

    def _ann_drag(self, e):
        if self.state != "annotate" or self.sel is None:
            return
        if self._moving:
            self._move_to(e.x_root, e.y_root)
            return
        if self._resizing is not None:
            self._resize_to(e.x, e.y)
            return
        x = max(0, min(self.sel[2] - 1, e.x))
        y = max(0, min(self.sel[3] - 1, e.y))
        cv = self.live_cv
        ox, oy = self.sel[0], self.sel[1]
        sx, sy = x + ox, y + oy
        sh = self._cur_shape
        if sh is None:
            if self.tool == "eraser" and self._eraser_cur is not None:
                try:
                    cv.coords(self._eraser_cur, x - ANN_ERASER_R, y - ANN_ERASER_R,
                              x + ANN_ERASER_R, y + ANN_ERASER_R)
                except tk.TclError:
                    pass
                self._erase_at(sx, sy)
                if self._erasing:
                    self._redraw_toolbar()
            return
        if sh["tool"] in ("pen", "marker"):
            pts = sh["pts"]
            if abs(pts[-2] - sx) + abs(pts[-1] - sy) < 2:
                return
            pts.extend((sx, sy))
            cv.coords(self._cur_item, *[v - (ox if i % 2 == 0 else oy) for i, v in enumerate(pts)])
        else:
            sh["x1"], sh["y1"] = sx, sy
            cv.coords(self._cur_item, sh["x0"] - ox, sh["y0"] - oy, sx - ox, sy - oy)

    def _ann_release(self, e):
        cv = self.live_cv
        if self._moving:
            self._moving = False
            self._mv_start = None
            self._mv_sel = None
            self._hover_handle = None
            self._set_cv_cursor("fleur" if self._space_down else self._tool_cursor())
            self._place_toolbar(flush=True)
            if self.sel is not None:
                self._draw_sel_label(*self.sel, flush=True)
            self.win.after_idle(self._keep_toolbar_top)
            return
        if self._resizing is not None:
            # 拖完选区：先把最后一次工具条几何落地，再轻提一次；不重复重设 topmost，避免闪一下
            self._resizing = None
            self._rs_start = None
            self._hover_handle = None
            self._set_cv_cursor(self._tool_cursor())
            self._place_toolbar(flush=True)
            if self.sel is not None:
                self._draw_sel_label(*self.sel, flush=True)
            self.win.after_idle(self._keep_toolbar_top)
            return
        self._keep_toolbar_top()
        self.win.after_idle(self._keep_toolbar_top)
        self.win.after(40, self._keep_toolbar_top)
        if self.tool == "eraser":
            if self._eraser_cur is not None:
                try:
                    cv.delete(self._eraser_cur)
                except tk.TclError:
                    pass
                self._eraser_cur = None
            self._erasing = False
            return
        sh = self._cur_shape
        item, self._cur_item = self._cur_item, None
        self._cur_shape = None
        if sh is None or self.state != "annotate":
            return
        if sh["tool"] in ("pen", "marker"):
            pts = sh["pts"]
            if len(pts) < 4 or (len(pts) == 4 and
                                abs(pts[2] - pts[0]) + abs(pts[3] - pts[1]) < 3):
                cv.delete(item)
                return
        elif sh["tool"] in ("line", "arrow"):
            # 箭头/直线保留起止点方向：不能像矩形那样把 x/y 各自排序
            if abs(sh["x1"] - sh["x0"]) < 3 and abs(sh["y1"] - sh["y0"]) < 3:
                cv.delete(item)
                return
        else:
            x0, x1 = sorted((sh["x0"], sh["x1"]))
            y0, y1 = sorted((sh["y0"], sh["y1"]))
            if x1 - x0 < 3 and y1 - y0 < 3:
                cv.delete(item)
                return
            sh["x0"], sh["y0"], sh["x1"], sh["y1"] = x0, y0, x1, y1
        self._push_undo()
        self.shapes.append(sh)
        self._redraw_ann()
        self._redraw_toolbar()

    # ---- 选区边框 / 四角手柄：标注阶段拖动调整截屏范围 ----
    def _tool_cursor(self) -> str:
        return {"eraser": "dotbox", "text": "xterm"}.get(self.tool, "crosshair")

    def _set_cv_cursor(self, cur: str):
        if cur == self._cursor_now:
            return
        cands = [cur]
        if cur.startswith("size_"):
            cands.append("sizing")
        if cur == "fleur":
            cands.extend(["size_all", "hand2"])
        cands.append("")
        for c in cands:
            if c == self._cursor_now:
                return
            try:
                self.live_cv.configure(cursor=c)
                self._cursor_now = c
                return
            except tk.TclError:
                continue

    def _move_grip_rect(self):
        """返回选区顶部中央移动柄的局部矩形 (x0, y0, x1, y1)，选区过小时返回 None。"""
        if self.sel is None:
            return None
        cw, ch = self.sel[2], self.sel[3]
        if cw < 42 or ch < 30:
            return None
        gw = min(40, cw - 10)
        gh = 20 if ch >= 40 else 16
        gx = (cw - gw) // 2
        gy = 6 if ch >= 40 else 4
        return gx, gy, gx + gw, gy + gh

    def _move_grip_at(self, x: float, y: float):
        r = self._move_grip_rect()
        if r is None:
            return None
        x0, y0, x1, y1 = r
        return r if x0 <= x <= x1 and y0 <= y <= y1 else None

    def _handle_at(self, x: float, y: float):
        """live_cv 局部坐标下判断是否落在选区四角/四边手柄上，返回 n/s/e/w/ne/nw/se/sw 或 None。"""
        if self.sel is None:
            return None
        cw, ch = self.sel[2], self.sel[3]
        if cw < 16 or ch < 16:
            return None
        cn = 10 if min(cw, ch) >= 30 else max(5, min(cw, ch) // 3)
        t = 6 if min(cw, ch) >= 30 else 3
        nl, nr = x < cn, x >= cw - cn
        nt, nb = y < cn, y >= ch - cn
        if nt and nl:
            return "nw"
        if nt and nr:
            return "ne"
        if nb and nl:
            return "sw"
        if nb and nr:
            return "se"
        if y < t:
            return "n"
        if y >= ch - t:
            return "s"
        if x < t:
            return "w"
        if x >= cw - t:
            return "e"
        return None

    def _draw_handles(self):
        """在选区四角与四边画调整手柄（仅画布图元，不会进入导出的图片）。"""
        cv = self.live_cv
        try:
            cv.delete("handle")
        except tk.TclError:
            return
        if self.sel is None:
            return
        cw, ch = self.sel[2], self.sel[3]
        k = 10 if min(cw, ch) >= 30 else max(4, min(cw, ch) // 3)
        k = min(k, max(3, cw // 2), max(3, ch // 2))
        kw = dict(fill="#ffffff", outline=C_ACCENT, width=1, tags=("handle",))
        for hx, hy in ((0, 0), (cw - k, 0), (0, ch - k), (cw - k, ch - k)):
            cv.create_rectangle(hx, hy, hx + k, hy + k, **kw)
        if cw >= 48:
            mx = cw // 2
            cv.create_rectangle(mx - 8, 0, mx + 8, 4, **kw)
            cv.create_rectangle(mx - 8, ch - 4, mx + 8, ch, **kw)
        if ch >= 48:
            my = ch // 2
            cv.create_rectangle(0, my - 8, 4, my + 8, **kw)
            cv.create_rectangle(cw - 4, my - 8, cw, my + 8, **kw)
        grip = self._move_grip_rect()
        if grip is not None:
            gx0, gy0, gx1, gy1 = grip
            cv.create_polygon(_rr_points(gx0, gy0, gx1, gy1, 7),
                              fill="#ffffff", outline=C_ACCENT, width=1,
                              tags=("handle", "move_grip"))
            gcx, gcy = (gx0 + gx1) / 2.0, (gy0 + gy1) / 2.0
            cv.create_line(gcx - 6, gcy, gcx + 6, gcy, fill=C_ACCENT, width=1.3,
                           arrow=tk.BOTH, arrowshape=(4, 4, 2), tags=("handle", "move_grip"))
            cv.create_line(gcx, gcy - 4, gcx, gcy + 4, fill=C_ACCENT, width=1.3,
                           arrow=tk.BOTH, arrowshape=(4, 4, 2), tags=("handle", "move_grip"))
        self._raise_live_chrome()

    def _resize_to(self, lx: float, ly: float):
        """按拖动的角/边从起始选区算出新范围并实时应用（夹在屏幕内、不小于最小尺寸）。"""
        if self._rs_start is None or self._resizing is None or self.sel is None:
            return
        h = self._resizing
        mx = max(0, min(self.w - 1, self.sel[0] + lx))
        my = max(0, min(self.h - 1, self.sel[1] + ly))
        sx0, sy0, sx1, sy1 = self._rs_start
        X0, Y0, X1, Y1 = sx0, sy0, sx1, sy1
        if "w" in h:
            X0 = min(mx, X1 - SEL_MIN)
        if "e" in h:
            X1 = max(mx + 1, X0 + SEL_MIN)
        if "n" in h:
            Y0 = min(my, Y1 - SEL_MIN)
        if "s" in h:
            Y1 = max(my + 1, Y0 + SEL_MIN)
        X0 = max(0, min(X0, self.w - SEL_MIN))
        Y0 = max(0, min(Y0, self.h - SEL_MIN))
        X1 = max(SEL_MIN, min(X1, self.w))
        Y1 = max(SEL_MIN, min(Y1, self.h))
        if X1 - X0 < SEL_MIN or Y1 - Y0 < SEL_MIN:
            return
        cur = self.sel
        if (X0, Y0, X1, Y1) == (cur[0], cur[1], cur[0] + cur[2], cur[1] + cur[3]):
            return
        self._apply_resize(X0, Y0, X1, Y1)

    def _apply_resize(self, X0: int, Y0: int, X1: int, Y1: int):
        """应用新的截屏范围：画布只换视口，底图沿用整屏原图，标注按屏幕坐标锚定不动。

        逐帧只做增量移动（画布 place、底图/标注整体平移、重画 8 个手柄与主画布蓝框），
        不再整条删除重绘标注、不再 tkraise 画布、不再重设工具条 topmost，
        这样拖手柄时既跟手又不会闪。
        """
        old = self.sel
        cw, ch = X1 - X0, Y1 - Y0
        dx = X0 - old[0] if old is not None else 0
        dy = Y0 - old[1] if old is not None else 0
        self.sel = (X0, Y0, cw, ch)
        cv = self.live_cv
        try:
            cv.place(x=X0, y=Y0, width=cw, height=ch)
            if dx or dy:
                if self.live_bg_item is not None:
                    cv.move(self.live_bg_item, -dx, -dy)
                cv.move("ann", -dx, -dy)
        except tk.TclError:
            return
        try:
            if self.live_sel_rect is not None:
                cv.coords(self.live_sel_rect, 0, 0, max(1, cw - 1), max(1, ch - 1))
        except tk.TclError:
            pass
        self._draw_handles()
        self._draw_sel_label(X0, Y0, cw, ch)
        self._place_toolbar(flush=False)

    # ---- 选区整体移动：拖顶部移动柄或按住空格在选区内拖动 ----
    def _start_move(self, e):
        if self.sel is None:
            return
        self._moving = True
        self._resizing = None
        self._rs_start = None
        self._hover_handle = None
        self._mv_start = (int(e.x_root), int(e.y_root))
        self._mv_sel = self.sel
        self._set_cv_cursor("fleur")

    def _move_to(self, rx: int, ry: int):
        if (not self._moving or self._mv_start is None or
                self._mv_sel is None or self.sel is None):
            return
        sx, sy, cw, ch = self._mv_sel
        dx = int(rx) - self._mv_start[0]
        dy = int(ry) - self._mv_start[1]
        nx = max(0, min(self.w - cw, sx + dx))
        ny = max(0, min(self.h - ch, sy + dy))
        if nx == self.sel[0] and ny == self.sel[1]:
            return
        self._apply_move(nx, ny)

    def _apply_move(self, X0: int, Y0: int):
        """整体移动选区：画布与底图/标注按同一增量平移，标注锚定屏幕坐标不变。

        Tk 的 place 几何请求要到空闲时才落地，若与画布图元平移分属不同帧，
        整块选区会出现“内容先移、窗口后跟”的抖动；这里在提交 place 目标后
        立即用 SetWindowPos 同步移动子画布窗口，使窗口位置与画布内容同一帧生效。
        移动不改变尺寸，因此无需重建手柄。
        """
        old = self.sel
        if old is None:
            return
        cw, ch = old[2], old[3]
        dx, dy = X0 - old[0], Y0 - old[1]
        if not dx and not dy:
            return
        self.sel = (X0, Y0, cw, ch)
        cv = self.live_cv
        try:
            if self.live_bg_item is not None:
                cv.move(self.live_bg_item, -dx, -dy)
            cv.move("ann", -dx, -dy)
            cv.place(x=X0, y=Y0, width=cw, height=ch)
            # 先把平移后的画布内容真正刷到窗口表面，再同步移动窗口；
            # 否则窗口已经到新位置、画布仍是上一帧的截图偏移，拖动时内容会一帧一帧回弹抖动。
            # 实测同步重绘约 0.6~1.2 ms，足够跟手。
            cv.update_idletasks()
            user32.SetWindowPos(
                c_void(cv.winfo_id()), None, X0, Y0, 0, 0,
                SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE,
            )
        except Exception:
            logging.exception("移动选区画布失败")
            return
        self._draw_sel_label(X0, Y0, cw, ch)
        self._place_toolbar(flush=False)

    # ---- 标注图形重绘 / 橡皮擦命中测试 ----
    def _redraw_ann(self):
        """重画全部标注：形状坐标以整屏为基准，画到画布上时减去当前选区原点。"""
        cv = self.live_cv
        try:
            cv.delete("ann")
            if self.live_bg_item is not None and self.sel is not None:
                cv.coords(self.live_bg_item, -self.sel[0], -self.sel[1])
        except tk.TclError:
            return
        if self.sel is None:
            return
        ox, oy = self.sel[0], self.sel[1]
        for sh in self.shapes:
            self._draw_shape_item(cv, sh, ox, oy)
        self._raise_live_chrome()

    @staticmethod
    def _draw_shape_item(cv: tk.Canvas, sh: dict, ox: int = 0, oy: int = 0) -> None:
        tool = sh["tool"]
        col = sh["color"]
        if tool == "rect":
            cv.create_rectangle(sh["x0"] - ox, sh["y0"] - oy, sh["x1"] - ox, sh["y1"] - oy,
                                outline=col, width=sh.get("width", 3), tags=("ann",))
        elif tool == "ellipse":
            cv.create_oval(sh["x0"] - ox, sh["y0"] - oy, sh["x1"] - ox, sh["y1"] - oy,
                           outline=col, width=sh.get("width", 3), tags=("ann",))
        elif tool == "mosaic":
            cv.create_rectangle(sh["x0"] - ox, sh["y0"] - oy, sh["x1"] - ox, sh["y1"] - oy,
                                outline="#ffffff", dash=(3, 2), width=1, fill="#101010",
                                stipple="gray50", tags=("ann",))
        elif tool == "line":
            cv.create_line(sh["x0"] - ox, sh["y0"] - oy, sh["x1"] - ox, sh["y1"] - oy,
                           fill=col, width=sh.get("width", 3),
                           capstyle=tk.ROUND, tags=("ann",))
        elif tool == "arrow":
            cv.create_line(sh["x0"] - ox, sh["y0"] - oy, sh["x1"] - ox, sh["y1"] - oy, fill=col,
                           width=sh.get("width", 3), arrow=tk.LAST, arrowshape=(10, 12, 4), tags=("ann",))
        elif tool in ("pen", "marker"):
            pts = sh["pts"]
            lpts = [v - (ox if i % 2 == 0 else oy) for i, v in enumerate(pts)]
            cv.create_line(*lpts, fill=col, width=sh.get("width", 3),
                           capstyle=tk.ROUND, joinstyle=tk.ROUND,
                           stipple="gray50" if tool == "marker" else "", tags=("ann",))
        elif tool == "text":
            cv.create_text(sh["x"] - ox, sh["y"] - oy, anchor="nw", text=sh["text"], fill=col,
                           font=(ANN_FONT_FACE, -int(sh.get("size", ANN_TEXT_SIZE))), tags=("ann",))

    @staticmethod
    def _seg_dist(px, py, ax, ay, bx, by):
        dx, dy = bx - ax, by - ay
        l2 = dx * dx + dy * dy
        if l2 <= 0:
            return math.hypot(px - ax, py - ay)
        t = max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / l2))
        return math.hypot(px - (ax + dx * t), py - (ay + dy * t))

    @staticmethod
    def _shape_hit(sh: dict, x: float, y: float, r: float) -> bool:
        """判断点 (x, y) 半径 r 的橡皮擦是否命中某个标注形状。"""
        tool = sh["tool"]
        pad = r + sh.get("width", 3) / 2.0
        if tool in ("pen", "marker"):
            pts = sh["pts"]
            for i in range(0, len(pts) - 2, 2):
                if ShotOverlay._seg_dist(x, y, pts[i], pts[i + 1], pts[i + 2], pts[i + 3]) <= pad:
                    return True
            return False
        if tool == "text":
            return (sh["x"] - r <= x <= sh["x"] + sh.get("w", 48) + r and
                    sh["y"] - r <= y <= sh["y"] + sh.get("h", ANN_TEXT_SIZE + 6) + r)
        if tool == "line":
            return ShotOverlay._seg_dist(x, y, sh["x0"], sh["y0"], sh["x1"], sh["y1"]) <= pad
        x0, x1 = sorted((sh["x0"], sh["x1"]))
        y0, y1 = sorted((sh["y0"], sh["y1"]))
        return x0 - pad <= x <= x1 + pad and y0 - pad <= y <= y1 + pad

    def _erase_at(self, x: int, y: int):
        keep, removed = [], False
        for sh in self.shapes:
            if self._shape_hit(sh, x, y, ANN_ERASER_R):
                removed = True
            else:
                keep.append(sh)
        if not removed:
            return
        if not self._erasing:
            # 一次拖动只记一档撤销：记录擦除前的形状集合
            self._push_undo()
            self._erasing = True
        self.shapes = keep
        self._redraw_ann()

    # ---- 文字标注：画布内联输入框，回车落成标注 ----
    def _start_text_entry(self, x: int, y: int):
        cv = self.live_cv
        if self.sel is None:
            return
        sx = max(0, min(self.w - 1, self.sel[0] + x))
        sy = max(0, min(self.h - 1, self.sel[1] + y))
        idx = (sy * self.w + sx) * 3
        # 取点击处底图像素作输入框底色，视觉上接近“直接写在画面上”
        bg = "#%02x%02x%02x" % (self.rgb[idx], self.rgb[idx + 1], self.rgb[idx + 2])
        ent = tk.Entry(cv, font=(ANN_FONT_FACE, -ANN_TEXT_SIZE), fg=self.color, bg=bg,
                       insertbackground=self.color, relief="flat", bd=0, highlightthickness=1,
                       highlightbackground=self.color, highlightcolor=self.color)
        ent.place(x=x, y=y)
        self._text_entry = ent
        ent.bind("<Return>", self._text_entry_commit)
        ent.bind("<KP_Enter>", self._text_entry_commit)
        ent.bind("<Escape>", self._text_entry_cancel)
        ent.bind("<Control-z>", self._text_entry_cancel)
        try:
            ent.focus_force()
        except tk.TclError:
            pass

    def _text_entry_commit(self, e=None):
        self._commit_text_entry()
        return "break"

    def _text_entry_cancel(self, e=None):
        self._cancel_text_entry()
        return "break"

    def _cancel_text_entry(self):
        ent, self._text_entry = self._text_entry, None
        if ent is not None:
            try:
                ent.destroy()
            except tk.TclError:
                pass

    def _commit_text_entry(self):
        ent, self._text_entry = self._text_entry, None
        if ent is None:
            return
        try:
            txt = ent.get().strip()
            pos = (int(ent.winfo_x()), int(ent.winfo_y()))
        except tk.TclError:
            txt, pos = "", (0, 0)
        try:
            ent.destroy()
        except tk.TclError:
            pass
        if not txt or self.state != "annotate" or self.sel is None:
            return
        x, y = pos[0] + self.sel[0], pos[1] + self.sel[1]
        tw, th = measure_text_px(txt, ANN_TEXT_SIZE)
        self._push_undo()
        self.shapes.append({"tool": "text", "color": self.color, "x": x, "y": y,
                            "text": txt, "size": ANN_TEXT_SIZE, "w": tw, "h": th})
        self._redraw_ann()
        self._redraw_toolbar()

    # ---- 撤销 / 重做 / 清空（快照式，橡皮擦也可撤销） ----
    def _push_undo(self):
        self.undo_stack.append([dict(s) for s in self.shapes])
        if len(self.undo_stack) > 60:
            self.undo_stack.pop(0)
        self.redo_stack.clear()

    def _undo(self):
        if self.state != "annotate":
            return "break"
        self._commit_text_entry()
        if not self.undo_stack:
            return "break"
        self.redo_stack.append([dict(s) for s in self.shapes])
        self.shapes = [dict(s) for s in self.undo_stack.pop()]
        self._redraw_ann()
        self._redraw_toolbar()
        return "break"

    def _redo(self):
        if self.state != "annotate":
            return "break"
        self._commit_text_entry()
        if not self.redo_stack:
            return "break"
        self.undo_stack.append([dict(s) for s in self.shapes])
        self.shapes = [dict(s) for s in self.redo_stack.pop()]
        self._redraw_ann()
        self._redraw_toolbar()
        return "break"

    def _clear(self):
        if self.state != "annotate":
            return "break"
        self._cancel_text_entry()
        if self.shapes:
            self._push_undo()
            self.shapes = []
            self._redraw_ann()
            self._redraw_toolbar()
        return "break"

    # ---- 全局按键 ----
    def _key_escape(self, e=None):
        if self.state == "annotate":
            self._back_to_select()
            return "break"
        if self.state == "select":
            self._close()
            return "break"
        return None

    def _key_return(self, e=None):
        if self.state == "annotate":
            self._finish("pin")
            return "break"
        return None

    def _key_undo(self, e=None):
        if self.state == "annotate":
            return self._undo()
        return None

    def _key_redo(self, e=None):
        if self.state == "annotate":
            return self._redo()
        return None

    def _key_space_down(self, e=None):
        if (self.state == "annotate" and self._text_entry is None
                and not self._cur_shape and not self._resizing and not self._moving):
            self._space_down = True
            self._set_cv_cursor("fleur")
        return None

    def _key_space_up(self, e=None):
        if self._space_down:
            self._space_down = False
            if (self.state == "annotate" and not self._cur_shape
                    and not self._resizing and not self._moving):
                self._set_cv_cursor(self._tool_cursor())
        return None

    # ---- 完成 / 复制 / 保存 / 取消 ----
    def _finish(self, action: str):
        if self.state != "annotate" or self.sel is None:
            return
        self._hide_tip()
        if action == "cancel":
            self._cancel_text_entry()
        else:
            self._commit_text_entry()
        self.state = "done"
        x1, y1, cw, ch = self.sel
        ax, ay = self.x0 + x1, self.y0 + y1
        if action == "cancel":
            self._close()
            return
        buf = bytearray(crop_rgb(self.rgb, self.w, x1, y1, cw, ch))
        for sh in self.shapes:
            try:
                rasterize_shape(buf, cw, ch, shift_shape(sh, -x1, -y1))
            except Exception:
                logging.exception("标注光栅化失败：%s", sh.get("tool"))
        rgb = bytes(buf)
        png = rgb_to_png(rgb, cw, ch)
        self._close()
        app = self.app
        if action == "pin":
            app.create_pin(rgb, cw, ch, ax, ay, png=png)
        elif action == "copy":
            ok = copy_rgb_to_clipboard(rgb, cw, ch, png)
            toast(app, "已复制到剪贴板" if ok else "复制失败：剪贴板被占用", ax, ay + ch + 8)
        elif action == "save":
            ok, info = save_png_file(png)
            toast(app, f"已保存：{info}" if ok else f"保存失败：{info}", ax, ay + ch + 8, 2200)

    def _back_to_select(self):
        """标注阶段退回框选阶段：保留原截图底图，允许重新拉框，再按 Esc 才退出整个截图。"""
        if self.state != "annotate":
            return
        if self._hover_job is not None:
            try:
                self.win.after_cancel(self._hover_job)
            except tk.TclError:
                pass
            self._hover_job = None
        self._cancel_text_entry()
        self._hide_tip()
        self._tip = None
        tb, self.toolbar = self.toolbar, None
        self.tb_cv = None
        self._tb_hits = []
        self._tb_seps = []
        self._tb_hover = None
        if tb is not None:
            try:
                tb.withdraw()
            except tk.TclError:
                pass
            try:
                tb.destroy()
            except tk.TclError:
                pass
        lw, self.sel_lbl_win = self.sel_lbl_win, None
        self.sel_lbl_cv = None
        self._sel_lbl_bg_item = None
        self._sel_lbl_txt_item = None
        self._sel_lbl_font = None
        self._sel_lbl_text = ""
        self._sel_lbl_pos = None
        if lw is not None:
            try:
                lw.withdraw()
            except tk.TclError:
                pass
            try:
                lw.destroy()
            except tk.TclError:
                pass
        self.live_sel_rect = None
        cv = self.live_cv
        try:
            cv.delete("all")
            cv.place_forget()
            cv.configure(cursor="")
        except tk.TclError:
            pass
        self.live_bg_item = None
        self.live_img = None
        self.crop_img = None
        self.live_mode = ""
        self.sel = None
        self.shapes = []
        self.undo_stack = []
        self.redo_stack = []
        self._cur_shape = None
        self._cur_item = None
        self._eraser_cur = None
        self._resizing = None
        self._rs_start = None
        self._hover_handle = None
        self._moving = False
        self._mv_start = None
        self._mv_sel = None
        self._space_down = False
        self._cursor_now = ""
        self.dragging = False
        self.dirty = False
        self.state = "select"
        self._hide_sel()
        self._hide_loupe()
        self.last_cursor = (-1, -1)
        self.last_hover = 0.0
        self.win.focus_force()
        self._hover_initial()

    # ---- 清理 ----
    def _close(self):
        if getattr(self, "_closing", False):
            return
        self._closing = True
        self._cancel_text_entry()
        self._hide_tip()
        self.state = "closed"
        if self._hover_job is not None:
            try:
                self.win.after_cancel(self._hover_job)
            except tk.TclError:
                pass
            self._hover_job = None

        # 收集需要强制重绘的屏幕区域，清除关闭覆盖层后的边框/放大镜残影
        rects = []
        for w in (self.toolbar, self.loupe, self.sel_lbl_win):
            if w is not None:
                try:
                    if w.winfo_viewable():
                        rects.append((w.winfo_x(), w.winfo_y(), w.winfo_width(), w.winfo_height()))
                except tk.TclError:
                    pass
        if self.sel is not None:
            x, y, cw, ch = self.sel
            rects.append((self.x0 + x, self.y0 + y, cw, ch))

        r = self.app.root
        for seq, fid in self._all_binds:
            try:
                r.unbind_all(seq)
            except tk.TclError:
                pass
            try:
                r.deletecommand(fid)
            except tk.TclError:
                pass
        self._all_binds.clear()

        for w in (self.toolbar, self.loupe, self.sel_lbl_win, self.win):
            if w is None:
                continue
            try:
                w.withdraw()
            except tk.TclError:
                pass
        try:
            self.win.update_idletasks()
        except tk.TclError:
            pass
        for w in (self.toolbar, self.loupe, self.sel_lbl_win, self.win):
            if w is None:
                continue
            try:
                w.destroy()
            except tk.TclError:
                pass
        if self.app.overlay is self:
            self.app.overlay = None
        for rx, ry, rw, rh in rects:
            force_repaint_screen_rect(rx, ry, rw, rh)
        if rects:
            try:
                r.after(50, lambda rs=list(rects): [force_repaint_screen_rect(*it) for it in rs])
            except tk.TclError:
                pass


def _subseq(q: str, text: str) -> bool:
    """q 的字符是否按顺序出现在 text 中（两者都已小写并去空格）；命中后立即返回。"""
    i = 0
    n = len(q)
    for ch in text:
        if ch == q[i]:
            i += 1
            if i == n:
                return True
    return False


def fuzzy_match(query: str, text: str) -> bool:
    """子序列模糊匹配：'chr' 能匹配 'Google Chrome' 这类缩写输入。"""
    q = query.lower().replace(" ", "")
    if not q:
        return False
    return _subseq(q, text.lower().replace(" ", ""))


START_MENU_DIRS = [
    Path(os.environ.get("APPDATA") or Path.home()) / "Microsoft" / "Windows" / "Start Menu" / "Programs",
    Path(os.environ.get("PROGRAMDATA") or "C:/ProgramData") / "Microsoft" / "Windows" / "Start Menu" / "Programs",
]
_APP_CACHE: list[tuple[str, str]] | None = None


def start_menu_apps() -> list[tuple[str, str]]:
    """扫描开始菜单快捷方式（启动应用用），结果进程内缓存。"""
    global _APP_CACHE
    if _APP_CACHE is not None:
        return _APP_CACHE
    seen = set()
    apps: list[tuple[str, str]] = []
    for root in START_MENU_DIRS:
        try:
            for p in root.rglob("*.lnk"):
                name = p.stem
                low = name.lower()
                if low in seen or low.startswith("uninstall"):
                    continue
                seen.add(low)
                apps.append((name, str(p)))
        except OSError:
            continue
    apps.sort(key=lambda x: x[0].lower())
    _APP_CACHE = apps
    return apps


class _PaletteSearchWorker:
    """搜索面板专用后台线程：独占一个 Searcher 实例和 SQLite 只读连接，避免查询阻塞 Tk 主线程。"""

    def __init__(self, db_path):
        self.db_path = db_path
        self._req: "queue.Queue" = queue.Queue()
        self._res: "queue.Queue" = queue.Queue()
        self._thread = threading.Thread(target=self._run, daemon=True, name="palette-search")
        self._thread.start()

    def submit(self, seq: int, q: str) -> None:
        self._req.put((seq, q))

    def poll(self):
        """非阻塞取出一个查询结果；没有则返回 None。"""
        try:
            return self._res.get_nowait()
        except queue.Empty:
            return None

    def close(self) -> None:
        self._req.put(None)
        if self._thread.is_alive():
            self._thread.join(timeout=0.8)

    def _run(self) -> None:
        searcher = Searcher(self.db_path)
        try:
            # 不阻塞等待快照构建：先让后台线程异步预热，期间查询走 SQL 兜底，快照就绪后自动切回内存路径
            searcher.warm_async(cooldown=0.0)
        except Exception:
            logging.exception("搜索快照预热失败")
        try:
            while True:
                item = self._req.get()
                if item is None:
                    break
                seq, q = item
                # 合并连续输入：队列里已有更新的查询时丢弃旧查询，只处理最新一条
                while True:
                    try:
                        nxt = self._req.get_nowait()
                    except queue.Empty:
                        break
                    if nxt is None:
                        return
                    seq, q = nxt
                try:
                    rows = searcher.search(q)
                except Exception:
                    logging.exception("后台搜索失败")
                    rows = []
                self._res.put((seq, q, rows))
        finally:
            searcher.close()


class Palette:
    """搜索面板：极简模式。空输入时只显示一个输入框，输入后才在下方显示结果列表。"""
    def __init__(self, app: "App"):
        self.app = app
        s = app.scale
        self._s = s
        self.width = int(620 * s)
        self.visible = False
        # 每条结果存 (kind, label, payload, icon)，便于后台结果回来时重新拼列表
        self.items: list[tuple[str, str, str, str]] = []
        self._local_items: list[tuple[str, str, str, str]] = []
        self._file_items: list[tuple[str, str, str, str]] = []
        self._job = None
        self._focus_job = None
        self._seq = 0                       # 搜索请求序号，忽略过期结果
        self._searching = False
        self._list_open = False
        self._last_q: str | None = None   # 上次刷新时的查询词，未变则不重复检索/重绘
        self._last_h = -1                  # 上次定位窗口时的可见行数
        self._apps_norm: list[tuple[str, str, str]] | None = None
        self._apps_norm_at = 0.0

        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.configure(bg=C_ACCENT)  # 1px 高亮描边
        outer = tk.Frame(self.win, bg=C_BG)
        outer.pack(fill="both", expand=True, padx=1, pady=1)

        self.entry = tk.Entry(
            outer, font=("Microsoft YaHei UI", 13), bg=C_BG, fg=C_FG,
            insertbackground=C_ACCENT, relief="flat", bd=0, highlightthickness=0,
        )
        self.entry.pack(fill="x", padx=int(14 * s), pady=(int(12 * s), int(10 * s)), ipady=int(3 * s))

        # 结果区默认不显示，仅在输入并出现结果时展开
        self.sep = tk.Frame(outer, bg=C_SEP, height=1)
        self.listbox = tk.Listbox(
            outer, height=1, font=("Microsoft YaHei UI", 10), bg=C_BG, fg=C_FG,
            selectbackground=C_ACCENT, selectforeground="#ffffff", activestyle="none",
            relief="flat", bd=0, highlightthickness=0, exportselection=False,
        )

        e = self.entry
        e.bind("<KeyRelease>", self._on_keyrelease)
        e.bind("<Down>", lambda ev: self._move(1))
        e.bind("<Up>", lambda ev: self._move(-1))
        e.bind("<Return>", self._on_return)
        e.bind("<KP_Enter>", self._on_return)
        e.bind("<Control-Return>", lambda ev: self._on_return_kind(ev, "folder"))
        e.bind("<Shift-Return>", lambda ev: self._on_return_kind(ev, "copy"))
        e.bind("<Alt-Return>", lambda ev: self._on_return_kind(ev, "copy_file"))
        e.bind("<Escape>", lambda ev: self.hide())
        self.win.bind("<Escape>", lambda ev: self.hide())
        self.win.bind("<FocusOut>", self._on_focus_out, add="+")
        self.listbox.bind("<Double-Button-1>", self._on_dblclick)
        self.listbox.bind("<ButtonRelease-1>", lambda ev: self.entry.focus_set())
        self.listbox.bind("<Button-3>", self._on_right_click)
        self._search_worker = _PaletteSearchWorker(DB_PATH)

    # ---- 显隐 ----
    def show(self):
        if self.app.overlay is not None:
            return
        self.entry.delete(0, "end")
        self._last_q = None
        self._last_h = -1
        self._file_items = []
        self._searching = False
        self.visible = True
        self.win.deiconify()
        self.refresh(force=True)
        self.win.lift()
        self.win.attributes("-topmost", True)
        self.win.focus_force()
        self.entry.focus_force()

    def hide(self):
        self.visible = False
        for attr in ("_job", "_focus_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.win.after_cancel(job)
                except Exception:
                    pass
                setattr(self, attr, None)
        try:
            self.win.withdraw()
        except tk.TclError:
            pass

    def close(self) -> None:
        """关闭搜索面板后台线程（程序退出时调用）。"""
        self.hide()
        try:
            self._search_worker.close()
        except Exception:
            logging.exception("关闭搜索后台线程失败")

    def toggle(self):
        if self.visible:
            self.hide()
        else:
            self.show()

    def _on_focus_out(self, e=None):
        """焦点离开面板时延迟检查一次：点列表/切到子控件不隐藏，切到其他窗口才收起。"""
        if not self.visible:
            return
        if self._focus_job is not None:
            try:
                self.win.after_cancel(self._focus_job)
            except Exception:
                pass
        try:
            self._focus_job = self.win.after(120, self._hide_if_focus_lost)
        except tk.TclError:
            self._focus_job = None

    def _hide_if_focus_lost(self):
        self._focus_job = None
        if not self.visible:
            return
        try:
            fw = self.win.focus_displayof()
        except Exception:
            fw = None
        if fw is None:
            self.hide()
            return
        try:
            path = str(fw)
        except Exception:
            path = ""
        win_path = str(self.win)
        if not (path == win_path or path.startswith(win_path + ".")):
            self.hide()

    def _place(self):
        self.win.update_idletasks()
        h = max(self.win.winfo_reqheight(), 1)
        # 面板跟随鼠标所在显示器居中（工作区不含任务栏），而不是固定留在主屏
        pt = wt.POINT()
        if not user32.GetCursorPos(ctypes.byref(pt)):
            pt.x = pt.y = 0
        wl, wt_, wr, wb = monitor_work_area_at(pt.x, pt.y)
        rw, rh = max(1, wr - wl), max(1, wb - wt_)
        x = wl + max(0, (rw - self.width) // 2)
        y = wt_ + int(rh * 0.18)
        if y + h > wb:
            y = max(wt_, wb - h)
        self.win.geometry(f"{self.width}x{h}+{x}+{y}")
        # 无边框窗口首次 deiconify 时必须立即刷新生效，否则位置会被重置到屏幕左上角
        self.win.update_idletasks()

    # ---- 搜索 ----
    def _on_keyrelease(self, e):
        if e.keysym in ("Up", "Down", "Left", "Right", "Return", "Escape", "Tab",
                        "Shift_L", "Shift_R", "Control_L", "Control_R", "Alt_L", "Alt_R"):
            return
        if self._job is not None:
            try:
                self.win.after_cancel(self._job)
            except Exception:
                pass
        self._job = self.win.after(75, self.refresh)

    def _get_apps_norm(self) -> list[tuple[str, str, str]]:
        """开始菜单应用列表（名称预先小写去空格），最多每 60 秒刷新一次以识别新装应用。"""
        now = time.time()
        if self._apps_norm is None or now - self._apps_norm_at >= 60.0:
            try:
                apps = start_menu_apps()
            except Exception:
                logging.exception("读取开始菜单应用失败")
                apps = []
            if apps or self._apps_norm is None:
                self._apps_norm = [(n, p, n.lower().replace(" ", "")) for n, p in apps]
            self._apps_norm_at = now
        return self._apps_norm

    def refresh(self, force: bool = False):
        self._job = None
        q = self.entry.get().strip()
        if not force and q == self._last_q:
            return  # 查询词未变（如光标移动/窗口重定位）：不重查、不重建列表
        self._last_q = q
        self._seq += 1
        seq = self._seq
        self._local_items = []
        self._file_items = []
        self._searching = False

        if q:
            # 1) 计算器
            res = calc_lookup(q)
            if res is not None:
                self._local_items.append(("calc", f"= {res}", res, "∎"))

            # 2) 内置启动命令 + 开始菜单应用（模糊匹配，预归一化后直接做子序列扫描）
            ql = q.lower()
            qn = ql.replace(" ", "")
            for lname, keys, cmd in LAUNCHERS:
                if ql in lname.lower() or any(fuzzy_match(ql, k) for k in keys.split()):
                    self._local_items.append(("launcher", lname, cmd, "▶"))
            if len(qn) >= 2:
                app_hits = 0
                for aname, lnk, norm in self._get_apps_norm():
                    if _subseq(qn, norm):
                        self._local_items.append(("app", aname, lnk, "▶"))
                        app_hits += 1
                        if app_hits >= 5:
                            break

            # 3) 本地文件交给后台线程查询，主线程立即显示本地结果/搜索中
            self._searching = True
            self._render(placeholder="搜索中…")
            self._search_worker.submit(seq, q)
            return
        self._render()

    def poll_results(self):
        """由主循环定时调用：接收后台搜索线程的结果并刷新列表（过期结果直接丢弃）。"""
        while True:
            res = self._search_worker.poll()
            if res is None:
                break
            seq, q, rows = res
            if not self.visible or seq != self._seq:
                continue
            if q != self.entry.get().strip():
                continue
            files: list[tuple[str, str, str, str]] = []
            for name, path, is_dir in rows:
                icon = "📁" if is_dir else "📄"
                parent = os.path.dirname(path)
                files.append(("dir" if is_dir else "file", f"{name}    {parent}", path, icon))
            self._file_items = files
            self._searching = False
            self._render(preserve_selection=True)

    def _render(self, placeholder: str | None = None, preserve_selection: bool = False):
        items = list(self._local_items) + list(self._file_items)
        lines = [f"  {icon} {label}" for _kind, label, _payload, icon in items]
        if placeholder is not None and not items:
            lines.append(f"  {placeholder}")
        elif not items and self._last_q:
            lines.append("  未找到匹配项")

        self.items = items
        lb = self.listbox
        prev_sel = lb.curselection()
        lb.delete(0, "end")
        if lines:
            lb.insert("end", *lines)   # 一次性插入，免逐条 Tcl 调用

        # 空输入：只留一个框；有结果/提示才展开列表
        n = lb.size()
        if n > 0:
            lb.configure(height=max(1, min(9, n)))
            if not self._list_open:
                self.sep.pack(fill="x")
                lb.pack(fill="both", expand=True,
                        padx=int(6 * self._s), pady=int(6 * self._s))
                self._list_open = True
        elif self._list_open:
            self.sep.pack_forget()
            lb.pack_forget()
            self._list_open = False

        if items:
            sel = 0
            if preserve_selection and prev_sel:
                sel = min(prev_sel[0], len(items) - 1)
            lb.selection_clear(0, "end")
            lb.selection_set(sel)
            lb.activate(sel)
            lb.see(sel)
        # 只有可见结果行数变化（窗口高度会变）时才重新测量并定位窗口，
        # 避免每敲一个字都 update_idletasks 强制整窗重排重绘
        vis_rows = min(9, n) if n > 0 else 0
        if self.visible and vis_rows != self._last_h:
            self._last_h = vis_rows
            self._place()

    # ---- 键盘操作 ----
    def _selected(self):
        sel = self.listbox.curselection()
        if sel:
            return sel[0]
        return 0 if self.items else None

    def _move(self, delta: int):
        if not self.items:
            return "break"
        sel = self.listbox.curselection()
        i = (sel[0] if sel else -1) + delta
        i = max(0, min(len(self.items) - 1, i))
        self.listbox.selection_clear(0, "end")
        self.listbox.selection_set(i)
        self.listbox.activate(i)
        self.listbox.see(i)
        return "break"

    def _on_return(self, e):
        idx = self._selected()
        if idx is None:
            return "break"
        # 兜底：某些键盘布局/输入法下带修饰键的 <Control-Return> 未命中专用绑定
        if e.state & 0x0004:      # Ctrl
            mode = "folder"
        elif e.state & 0x0001:    # Shift
            mode = "copy"
        else:
            mode = "open"
        self._activate(idx, mode)
        return "break"

    def _on_return_kind(self, e, mode: str):
        idx = self._selected()
        if idx is not None:
            self._activate(idx, mode)
        return "break"

    def _on_dblclick(self, e):
        idx = self.listbox.nearest(e.y)
        if 0 <= idx < len(self.items):
            self._activate(idx, "open")

    def _on_right_click(self, e):
        idx = self.listbox.nearest(e.y)
        if idx < 0 or idx >= len(self.items):
            return "break"
        kind, _label, payload, _icon = self.items[idx]
        if kind not in ("file", "dir"):
            return "break"
        self.listbox.selection_clear(0, "end")
        self.listbox.selection_set(idx)
        self.listbox.activate(idx)
        menu = tk.Menu(self.win, tearoff=0)
        menu.add_command(
            label="打开文件夹" if kind == "dir" else "打开所在文件夹",
            command=lambda p=payload, d=(kind == "dir"): self._reveal_path(p, d),
        )
        try:
            menu.tk_popup(e.x_root, e.y_root)
        finally:
            try:
                menu.grab_release()
            except tk.TclError:
                pass
            # Windows 下 tk_popup 返回后菜单命令仍会在事件队列中派发，
            # 立即 destroy 会导致点击菜单项无反应；延迟销毁，留给命令执行时间。
            try:
                menu.after(150, menu.destroy)
            except tk.TclError:
                pass
        return "break"

    def _reveal_path(self, path: str, is_dir: bool):
        px, py = self.win.winfo_x() + 30, self.win.winfo_y() + 80
        self.hide()
        try:
            if is_dir and os.path.isdir(path):
                os.startfile(path)
                return
            if not os.path.exists(path):
                parent = os.path.dirname(path)
                if parent and os.path.isdir(parent):
                    os.startfile(parent)
                else:
                    toast(self.app, "文件已不存在", px, py)
                return
            subprocess.Popen(f'explorer /select,"{path}"')
        except OSError as e:
            logging.warning("打开所在文件夹失败 %s: %s", path, e)
            toast(self.app, f"打开失败：{e}", px, py)

    def _activate(self, idx: int, mode: str):
        if idx < 0 or idx >= len(self.items):
            return
        kind, label, payload, _icon = self.items[idx]
        px, py = self.win.winfo_x() + 30, self.win.winfo_y() + 80
        if kind == "calc":
            ok = copy_text_to_clipboard(payload)
            if ok:
                toast(self.app, f"已复制计算结果 {payload}", px, py)
            self.hide()
            return
        if kind == "launcher":
            self.hide()
            try:
                subprocess.Popen(payload)
            except OSError as e:
                logging.warning("启动失败 %s: %s", payload, e)
                toast(self.app, f"启动失败：{e}", px, py)
            return
        if kind == "app":
            self.hide()
            try:
                os.startfile(payload)
            except OSError as e:
                logging.warning("启动失败 %s: %s", payload, e)
                toast(self.app, f"启动失败：{e}", px, py)
            return
        # 以下为文件 / 目录
        if mode == "copy":
            copy_text_to_clipboard(payload)
            toast(self.app, "已复制路径", px, py)
            self.hide()
            return
        if mode == "copy_file":
            ok = copy_files_to_clipboard([payload])
            toast(self.app, "已复制文件，可在资源管理器粘贴" if ok else "复制文件失败",
                  px, py)
            self.hide()
            return
        self.hide()
        try:
            if mode == "folder":
                if os.path.isdir(payload):
                    os.startfile(payload)
                else:
                    subprocess.Popen(f'explorer /select,"{payload}"')
            else:
                os.startfile(payload)
                self.app.add_recent(payload)
        except OSError as e:
            logging.warning("打开失败 %s: %s", payload, e)
            toast(self.app, f"打开失败：{e}", px, py)


# ==========================================================================
# 录屏界面：区域选择 / 3 秒倒计时 / 悬浮控制条
# ==========================================================================
class RecSelectOverlay:
    """全屏压暗的录屏区域选择层：拖动框选录制区域，Enter 录全屏（虚拟桌面），Esc 取消。"""

    def __init__(self, app: "App", on_rect, on_cancel=None):
        self.app = app
        self.on_rect = on_rect
        self.on_cancel = on_cancel
        self._closed = False
        self.x0, self.y0, self.w, self.h = virtual_screen()
        self.rgb = grab_rgb(self.x0, self.y0, self.w, self.h)
        dim = self.rgb.translate(DIM_TABLE)
        self.bg = tk.PhotoImage(data=rgb_to_ppm(dim, self.w, self.h))
        self.sx = self.sy = 0
        self.dragging = False
        self.sel = None
        self._binds: list[tuple[str, str]] = []

        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.geometry(f"{self.w}x{self.h}+{self.x0}+{self.y0}")
        self.win.configure(bg="#000000")
        self.canvas = tk.Canvas(
            self.win, width=self.w, height=self.h, bg="#000000",
            highlightthickness=0, bd=0, cursor="crosshair",
        )
        self.canvas.pack(fill="both", expand=True)
        self.canvas.create_image(0, 0, anchor="nw", image=self.bg)

        # 顶部提示条
        tip_w = min(self.w - 40, 620)
        tx = (self.w - tip_w) // 2
        self.canvas.create_rectangle(tx, 18, tx + tip_w, 58, fill="#0b1220", outline=C_ACCENT)
        self.canvas.create_text(
            self.w // 2, 38, fill="#ffffff", font=("Microsoft YaHei UI", 10),
            text="拖动框选录制区域 · Enter 录制全屏 · Esc 取消",
        )
        self.rect = self.canvas.create_rectangle(
            0, 0, 0, 0, outline="#ef4444", width=2, state="hidden")
        self.lbl_bg = self.canvas.create_rectangle(
            0, 0, 0, 0, fill="#0b1220", outline="#ef4444", state="hidden")
        self.lbl = self.canvas.create_text(
            0, 0, anchor="nw", fill="#ffffff",
            font=("Microsoft YaHei UI", 9), text="", state="hidden",
        )

        self.canvas.bind("<Motion>", self._on_motion)
        self.canvas.bind("<ButtonPress-1>", self._on_press)
        self.canvas.bind("<B1-Motion>", self._on_drag)
        self.canvas.bind("<ButtonRelease-1>", self._on_release)
        r = app.root
        for seq, cb in (("<Escape>", self._cancel), ("<Return>", self._fullscreen),
                        ("<KP_Enter>", self._fullscreen)):
            fid = r.bind_all(seq, cb)
            self._binds.append((seq, fid))
        self.canvas.bind("<Button-3>", self._cancel)

        self.win.deiconify()
        self.win.update_idletasks()
        self.win.lift()
        self.win.focus_force()
        activate_top_window(self.win.winfo_id())

    def _xy(self, e) -> tuple[int, int]:
        try:
            x = int(e.x_root) - self.x0
            y = int(e.y_root) - self.y0
        except AttributeError:
            x, y = int(e.x), int(e.y)
        return max(0, min(self.w - 1, x)), max(0, min(self.h - 1, y))

    def _on_motion(self, e):
        x, y = self._xy(e)
        if self.dragging:
            self._update_rect(x, y)

    def _on_press(self, e):
        self.sx, self.sy = self._xy(e)
        self.dragging = True
        self.sel = None
        self.canvas.itemconfigure(self.rect, state="hidden")
        self.canvas.itemconfigure(self.lbl_bg, state="hidden")
        self.canvas.itemconfigure(self.lbl, state="hidden")

    def _on_drag(self, e):
        if not self.dragging:
            return
        x, y = self._xy(e)
        self._update_rect(x, y)

    def _update_rect(self, x: int, y: int):
        x1, y1 = min(self.sx, x), min(self.sy, y)
        x2, y2 = max(self.sx, x), max(self.sy, y)
        cw, ch = x2 - x1, y2 - y1
        self.sel = (x1, y1, cw, ch) if cw >= 2 and ch >= 2 else None
        if self.sel is None:
            self.canvas.itemconfigure(self.rect, state="hidden")
            self.canvas.itemconfigure(self.lbl_bg, state="hidden")
            self.canvas.itemconfigure(self.lbl, state="hidden")
            return
        self.canvas.coords(self.rect, x1, y1, x2, y2)
        self.canvas.itemconfigure(self.rect, state="normal")
        txt = f"{cw} × {ch}"
        lx, ly = x1 + 4, max(0, y1 - 22)
        self.canvas.coords(self.lbl_bg, lx, ly, lx + 92, ly + 20)
        self.canvas.coords(self.lbl, lx + 6, ly + 3)
        self.canvas.itemconfigure(self.lbl, text=txt, state="normal")
        self.canvas.itemconfigure(self.lbl_bg, state="normal")

    def _on_release(self, e):
        if not self.dragging:
            return
        self.dragging = False
        x, y = self._xy(e)
        self._update_rect(x, y)
        if self.sel is None:
            return
        cw, ch = self.sel[2], self.sel[3]
        if cw < 16 or ch < 16:
            self.sel = None
            self.canvas.itemconfigure(self.rect, state="hidden")
            self.canvas.itemconfigure(self.lbl_bg, state="hidden")
            self.canvas.itemconfigure(self.lbl, state="hidden")
            return
        sx = self.x0 + self.sel[0]
        sy = self.y0 + self.sel[1]
        self.close()
        if self.on_rect:
            self.on_rect(sx, sy, cw, ch)

    def _fullscreen(self, e=None):
        self.close()
        if self.on_rect:
            self.on_rect(self.x0, self.y0, self.w, self.h)
        return "break"

    def _cancel(self, e=None):
        self.close()
        if self.on_cancel:
            self.on_cancel()
        return "break"

    def close(self):
        if self._closed:
            return
        self._closed = True
        r = self.app.root
        for seq, fid in self._binds:
            try:
                r.unbind_all(seq)
            except tk.TclError:
                pass
            try:
                r.deletecommand(fid)
            except tk.TclError:
                pass
        self._binds.clear()
        try:
            self.win.destroy()
        except tk.TclError:
            pass
        self.bg = None
        self.rgb = b""
        if getattr(self.app, "rec_select", None) is self:
            self.app.rec_select = None
        force_repaint_screen_rect(self.x0, self.y0, self.w, self.h)


class RecCountdown:
    """录屏开始前的 3 秒倒计时小窗（不进入录制画面）。"""

    def __init__(self, app: "App", x: int, y: int, w: int, h: int, on_done):
        self.app = app
        self.rect = (x, y, w, h)
        self.on_done = on_done
        self.remaining = 3
        self._closed = False
        self._job = None
        self._esc_bind = None
        self._binds: list[tuple[str, str]] = []

        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        size = 150
        cx = x + (w - size) // 2
        cy = y + (h - size) // 2
        self.win.geometry(f"{size}x{size}+{cx}+{cy}")
        self.win.configure(bg="#111827")
        cv = tk.Canvas(self.win, width=size, height=size, bg="#111827",
                       highlightthickness=2, highlightbackground="#ef4444", bd=0)
        cv.pack(fill="both", expand=True)
        self.cv = cv
        self.num = cv.create_text(size // 2, 62, fill="#ffffff",
                                  font=("Segoe UI", 46, "bold"), text="3")
        cv.create_text(size // 2, 118, fill="#cbd5e1",
                       font=("Microsoft YaHei UI", 9), text="按 Esc 取消")
        r = app.root
        for seq, cb in (("<Escape>", self._esc),):
            fid = r.bind_all(seq, cb)
            self._binds.append((seq, fid))
        self.win.deiconify()
        self.win.update_idletasks()
        self.win.lift()
        self.win.focus_force()
        activate_top_window(self.win.winfo_id())
        self._job = self.win.after(1000, self._tick)

    def _tick(self):
        if self._closed:
            return
        self.remaining -= 1
        if self.remaining <= 0:
            self._finish()
            return
        try:
            self.cv.itemconfigure(self.num, text=str(self.remaining))
        except tk.TclError:
            return
        self._job = self.win.after(1000, self._tick)

    def _esc(self, e=None):
        self.cancel()
        return "break"

    def _finish(self):
        if self._closed:
            return
        rect = self.rect
        self.close()
        self.app.rec_countdown = None
        # 等倒计时窗口彻底从桌面消失再开始抓屏，避免录进倒计时
        self.app.root.after(150, lambda: self._start(rect))

    def _start(self, rect):
        try:
            if getattr(self.app, "_shutdown_done", False):
                return
            self.on_done(*rect)
        except Exception:
            logging.exception("启动录屏失败")

    def cancel(self):
        if self._closed:
            return
        self.close()
        if getattr(self.app, "rec_countdown", None) is self:
            self.app.rec_countdown = None

    def close(self):
        if self._closed:
            return
        self._closed = True
        if self._job is not None:
            try:
                self.win.after_cancel(self._job)
            except tk.TclError:
                pass
            self._job = None
        r = self.app.root
        for seq, fid in self._binds:
            try:
                r.unbind_all(seq)
            except tk.TclError:
                pass
            try:
                r.deletecommand(fid)
            except tk.TclError:
                pass
        self._binds.clear()
        x, y, w, h = self.rect
        cx, cy = x + (w - 150) // 2, y + (h - 150) // 2
        try:
            self.win.destroy()
        except tk.TclError:
            pass
        force_repaint_screen_rect(cx, cy, 150, 150)


class RecFrameOverlay:
    """录制中的选区边框：四边红色细条，置顶显示、不抢焦点，并从录制画面中排除。"""

    THICK = 3
    COLOR = "#ef4444"

    def __init__(self, app: "App", rect: tuple[int, int, int, int]):
        self.app = app
        self.rect = rect
        self._wins: list[tk.Toplevel] = []
        self._closed = False
        self.affinity_ok = True
        rx, ry, rw, rh = rect
        vx, vy, vw, vh = virtual_screen()
        t = self.THICK
        right, bottom = rx + rw, ry + rh
        vr, vb = vx + vw, vy + vh
        # 默认画在选区外侧，不遮挡选区内容；贴屏幕边缘时改画在选区内侧
        outer_x = rx - t >= vx and right + t <= vr
        outer_y = ry - t >= vy and bottom + t <= vb
        top_x = rx - t if outer_x else rx
        top_w = rw + 2 * t if outer_x else rw
        bottom_x, bottom_w = top_x, top_w
        left_y = ry - t if outer_y else ry
        left_h = rh + 2 * t if outer_y else rh
        right_y, right_h = left_y, left_h
        top_y = ry - t if ry - t >= vy else ry
        bottom_y = bottom if bottom + t <= vb else bottom - t
        left_x = rx - t if rx - t >= vx else rx
        right_x = right if right + t <= vr else right - t
        specs = (
            (top_x, top_y, top_w, t),
            (bottom_x, bottom_y, bottom_w, t),
            (left_x, left_y, t, left_h),
            (right_x, right_y, t, right_h),
        )
        for (x, y, w, h) in specs:
            if w <= 0 or h <= 0:
                continue
            try:
                win = tk.Toplevel(app.root)
                win.withdraw()
                win.overrideredirect(True)
                win.attributes("-topmost", True)
                win.configure(bg=self.COLOR)
                win.geometry(f"{w}x{h}+{x}+{y}")
                win.deiconify()
                win.update_idletasks()
                hwnd = user32.GetAncestor(win.winfo_id(), 2) or win.winfo_id()
                try:
                    ex = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
                    user32.SetWindowLongW(
                        hwnd, GWL_EXSTYLE, ex | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE)
                except Exception:
                    pass
                try:
                    ok = user32.SetWindowDisplayAffinity(hwnd, WDA_EXCLUDEFROMCAPTURE)
                    if not ok:
                        self.affinity_ok = False
                        logging.warning(
                            "录屏边框 SetWindowDisplayAffinity 失败 err=%s",
                            ctypes.get_last_error())
                except Exception:
                    self.affinity_ok = False
                    logging.exception("设置录屏边框抓屏排除失败")
                self._wins.append(win)
            except Exception:
                logging.exception("创建录屏边框窗口失败 rect=(%s,%s,%s,%s)", x, y, w, h)
        logging.info(
            "录屏边框已创建 rect=(%s,%s,%s,%s) strips=%d excluded=%s",
            rx, ry, rw, rh, len(self._wins), self.affinity_ok)

    def close(self):
        if self._closed:
            return
        self._closed = True
        for win in self._wins:
            try:
                win.destroy()
            except tk.TclError:
                pass
        self._wins.clear()
        if getattr(self.app, "rec_frame", None) is self:
            self.app.rec_frame = None


class RecControlBar:
    """录制中的悬浮控制条：计时、分段、暂停/继续、分段/停止；可拖动，并从录制画面中排除。"""

    def __init__(self, app: "App", recorder: ScreenRecorder, rect: tuple[int, int, int, int]):
        self.app = app
        self.recorder = recorder
        self.rect = rect
        self._closed = False
        self._job = None
        self._stopping = False
        self.bar_w, self.bar_h = 372, 40
        self._drag_off: tuple[int, int] | None = None
        self._pressed: str | None = None
        self._hit_regions = {
            "pause": (150, 212),
            "split": (218, 280),
            "stop": (286, 362),
        }
        self._last_seg = 1

        rx, ry, rw, rh = rect
        vx, vy, vw, vh = virtual_screen()
        # 优先放在选区外（下方 / 上方），空间不够时贴选区顶部，并尝试从抓屏中排除
        if ry + rh + self.bar_h + 12 <= vy + vh:
            bx = rx + (rw - self.bar_w) // 2
            by = ry + rh + 8
        elif ry - self.bar_h - 8 >= vy:
            bx = rx + (rw - self.bar_w) // 2
            by = ry - self.bar_h - 8
        else:
            bx = rx + max(8, (rw - self.bar_w) // 2)
            by = ry + 12
        bx = max(vx + 4, min(vx + vw - self.bar_w - 4, bx))
        by = max(vy + 4, min(vy + vh - self.bar_h - 4, by))
        self.bx, self.by = int(bx), int(by)

        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.geometry(f"{self.bar_w}x{self.bar_h}+{self.bx}+{self.by}")
        self.win.configure(bg="#111827")
        cv = tk.Canvas(self.win, width=self.bar_w, height=self.bar_h, bg="#111827",
                       highlightthickness=1, highlightbackground="#374151", bd=0,
                       cursor="arrow")
        cv.pack(fill="both", expand=True)
        self.cv = cv
        cv.create_oval(12, 14, 24, 26, fill="#ef4444", outline="")
        self.timer_id = cv.create_text(
            30, 20, anchor="w", text="00:00", fill="#ffffff",
            font=("Segoe UI", 12, "bold"))
        self.seg_id = cv.create_text(
            98, 20, anchor="w", text="分段 1", fill="#93c5fd",
            font=("Microsoft YaHei UI", 8))
        cv.create_rectangle(150, 8, 212, 32, fill="#2b303b", outline="#3c4350")
        self.pause_id = cv.create_text(
            181, 20, text="暂停", fill="#e5e7eb", font=("Microsoft YaHei UI", 9))
        cv.create_rectangle(218, 8, 280, 32, fill="#2b303b", outline="#3c4350")
        self.split_id = cv.create_text(
            249, 20, text="分段", fill="#e5e7eb", font=("Microsoft YaHei UI", 9))
        cv.create_rectangle(286, 8, 362, 32, fill="#dc2626", outline="")
        cv.create_text(324, 20, text="停止", fill="#ffffff",
                       font=("Microsoft YaHei UI", 9))
        cv.bind("<ButtonPress-1>", self._on_press)
        cv.bind("<B1-Motion>", self._on_motion)
        cv.bind("<ButtonRelease-1>", self._on_release)

        self.win.deiconify()
        self.win.update_idletasks()
        try:
            hwnd = user32.GetAncestor(self.win.winfo_id(), 2) or self.win.winfo_id()
            ok = user32.SetWindowDisplayAffinity(hwnd, WDA_EXCLUDEFROMCAPTURE)
            if not ok:
                logging.warning("SetWindowDisplayAffinity 失败 err=%s", ctypes.get_last_error())
        except Exception:
            logging.exception("设置窗口抓屏排除失败")
        self.win.lift()
        self._update()

    def _hit(self, x: int, y: int) -> str | None:
        if not (6 <= y <= 34):
            return None
        for name, (x0, x1) in self._hit_regions.items():
            if x0 <= x <= x1:
                return name
        return None

    def _on_press(self, e):
        if self._stopping:
            return
        hit = self._hit(int(e.x), int(e.y))
        if hit:
            self._pressed = hit
            logging.info("录屏控制条按下：%s local=(%d,%d) bar=(%d,%d)",
                         hit, int(e.x), int(e.y), self.bx, self.by)
            return
        self._pressed = None
        self._drag_off = (int(e.x_root) - self.bx, int(e.y_root) - self.by)
        logging.info("录屏控制条开始拖动 bar=(%d,%d)", self.bx, self.by)
        try:
            self.cv.configure(cursor="fleur")
        except tk.TclError:
            pass

    def _on_motion(self, e):
        if self._drag_off is None:
            return
        vx, vy, vw, vh = virtual_screen()
        nx = max(vx + 4, min(vx + vw - self.bar_w - 4, int(e.x_root) - self._drag_off[0]))
        ny = max(vy + 4, min(vy + vh - self.bar_h - 4, int(e.y_root) - self._drag_off[1]))
        if (nx, ny) == (self.bx, self.by):
            return
        self.bx, self.by = nx, ny
        try:
            self.win.geometry(f"+{nx}+{ny}")
        except tk.TclError:
            pass

    def _on_release(self, e):
        if self._drag_off is not None:
            self._drag_off = None
            try:
                self.cv.configure(cursor="arrow")
            except tk.TclError:
                pass
            logging.info("录屏控制条拖动至 (%d,%d)", self.bx, self.by)
            return
        hit = self._pressed
        self._pressed = None
        if not hit or self._stopping:
            return
        if self._hit(int(e.x), int(e.y)) != hit:
            return
        if hit == "pause":
            if self.recorder.paused:
                self.recorder.resume()
                logging.info("录屏控制条：继续")
            else:
                self.recorder.pause()
                logging.info("录屏控制条：暂停")
            self._update()
        elif hit == "split":
            self.app.split_recording()
        elif hit == "stop":
            logging.info("录屏控制条：停止")
            self.app.stop_recording()

    def set_stopping(self):
        self._stopping = True
        try:
            self.cv.itemconfigure(self.pause_id, text="保存中")
            self.cv.itemconfigure(self.timer_id, text="…")
            self.cv.itemconfigure(self.split_id, text="分段")
        except tk.TclError:
            pass

    def _update(self):
        if self._closed:
            return
        try:
            if not self._stopping:
                self.cv.itemconfigure(
                    self.pause_id, text="继续" if self.recorder.paused else "暂停")
                sec = int(self.recorder.elapsed())
                self.cv.itemconfigure(self.timer_id, text=f"{sec // 60:02d}:{sec % 60:02d}")
                seg_now = self.recorder.segment_no
                if seg_now != self._last_seg:
                    self._last_seg = seg_now
                    logging.info("录屏控制条：已切换到分段 %d", seg_now)
                self.cv.itemconfigure(self.seg_id, text=f"分段 {seg_now}")
        except tk.TclError:
            return
        self._job = self.win.after(200, self._update)

    def close(self):
        if self._closed:
            return
        self._closed = True
        if self._job is not None:
            try:
                self.win.after_cancel(self._job)
            except tk.TclError:
                pass
            self._job = None
        try:
            self.win.destroy()
        except tk.TclError:
            pass
        if getattr(self.app, "rec_bar", None) is self:
            self.app.rec_bar = None


class SettingsDialog:
    """设置窗口：自定义截图/录屏全局热键，开关系统声音/麦克风/摄像头画中画。"""

    def __init__(self, app: "App", settings: dict):
        self.app = app
        self._closed = False
        self.capturing: str | None = None
        self.pending_shot = settings.get("hotkey_shot", "F1")
        self.pending_rec = settings.get("hotkey_rec", "F2")
        self.var_audio_sys = tk.BooleanVar(value=bool(settings.get("audio_system", True)))
        self.var_audio_mic = tk.BooleanVar(value=bool(settings.get("audio_mic", True)))
        self.var_camera = tk.BooleanVar(value=bool(settings.get("camera_pip", True)))
        self.var_error = tk.StringVar(value="")

        self.win = tk.Toplevel(app.root)
        self.win.title("SnapSeek 设置")
        self.win.configure(bg="#1e1f22")
        self.win.resizable(False, False)
        self.win.attributes("-topmost", True)
        w, h = 480, 400
        px, py = app.root.winfo_pointerxy()
        mx0, my0, mx1, my1 = monitor_work_area_at(px, py)
        x = max(mx0, min(mx1 - w, mx0 + (mx1 - mx0 - w) // 2))
        y = max(my0, min(my1 - h, my0 + (my1 - my0 - h) // 2))
        self.win.geometry(f"{w}x{h}+{x}+{y}")
        self.win.protocol("WM_DELETE_WINDOW", self.close)

        bg = "#1e1f22"
        fg = "#e6e6e6"
        dim = "#9aa0a6"
        btn_bg = "#2b303b"
        btn_act = "#3a4150"
        tk.Label(self.win, text="快捷键", bg=bg, fg="#93c5fd",
                 font=("Microsoft YaHei UI", 10, "bold"), anchor="w").place(x=24, y=18)
        tk.Label(self.win, text="截图热键", bg=bg, fg=fg,
                 font=("Microsoft YaHei UI", 9), anchor="w").place(x=24, y=52)
        self.btn_shot = tk.Button(
            self.win, text=self.pending_shot, width=20, anchor="w",
            bg=btn_bg, fg=fg, activebackground=btn_act, activeforeground=fg,
            relief="flat", font=("Consolas", 10), cursor="hand2",
            command=lambda: self._begin_capture("shot"))
        self.btn_shot.place(x=120, y=46)
        tk.Label(self.win, text="录屏热键", bg=bg, fg=fg,
                 font=("Microsoft YaHei UI", 9), anchor="w").place(x=24, y=92)
        self.btn_rec = tk.Button(
            self.win, text=self.pending_rec, width=20, anchor="w",
            bg=btn_bg, fg=fg, activebackground=btn_act, activeforeground=fg,
            relief="flat", font=("Consolas", 10), cursor="hand2",
            command=lambda: self._begin_capture("rec"))
        self.btn_rec.place(x=120, y=86)
        tk.Label(self.win, text="点击按钮后按下新组合键（字母/数字需配合 Ctrl/Alt/Shift；Esc 取消捕获）",
                 bg=bg, fg=dim, font=("Microsoft YaHei UI", 8), anchor="w").place(x=24, y=126)

        tk.Label(self.win, text="录屏", bg=bg, fg="#93c5fd",
                 font=("Microsoft YaHei UI", 10, "bold"), anchor="w").place(x=24, y=164)
        for text, var, yy in (
            ("录制系统声音（WASAPI loopback）", self.var_audio_sys, 198),
            ("录制麦克风（无权限/无设备时自动跳过）", self.var_audio_mic, 230),
            ("摄像头画中画（合成到视频右下角）", self.var_camera, 262),
        ):
            tk.Checkbutton(
                self.win, text=text, variable=var, bg=bg, fg=fg,
                activebackground=bg, activeforeground=fg, selectcolor="#2b303b",
                highlightthickness=0, bd=0, font=("Microsoft YaHei UI", 9),
                anchor="w").place(x=24, y=yy)
        tk.Label(self.win, text="音频 AAC 128kbps / 48kHz 立体声；无音轨时自动按无声视频录制。",
                 bg=bg, fg=dim, font=("Microsoft YaHei UI", 8), anchor="w").place(x=24, y=300)

        self.lbl_error = tk.Label(self.win, textvariable=self.var_error, bg=bg, fg="#f87171",
                                  font=("Microsoft YaHei UI", 8), anchor="w")
        self.lbl_error.place(x=24, y=326)

        def mkbtn(text, x, cmd, primary=False):
            b = tk.Button(
                self.win, text=text, width=11, height=1,
                bg="#2563eb" if primary else btn_bg,
                fg="#ffffff" if primary else fg,
                activebackground="#1d4ed8" if primary else btn_act,
                activeforeground="#ffffff", relief="flat",
                font=("Microsoft YaHei UI", 9), cursor="hand2", command=cmd)
            b.place(x=x, y=354)
            return b

        mkbtn("保存", 120, self._save, primary=True)
        mkbtn("恢复默认", 214, self._restore_defaults)
        mkbtn("取消", 308, self.close)

        self.win.bind("<KeyPress>", self._on_key)
        self.win.bind("<Escape>", self._on_escape)
        self.win.deiconify()
        self.win.update_idletasks()
        self.win.lift()
        self.win.focus_force()
        try:
            self.win.grab_set()
        except tk.TclError:
            pass

    def _begin_capture(self, which: str):
        self.capturing = which
        self.var_error.set("")
        btn = self.btn_shot if which == "shot" else self.btn_rec
        try:
            btn.configure(text="请按新快捷键…", bg="#3b82f6", fg="#ffffff")
            self.win.focus_force()
        except tk.TclError:
            pass

    def _cancel_capture(self):
        self.capturing = None
        try:
            self.btn_shot.configure(text=self.pending_shot, bg="#2b303b", fg="#e6e6e6")
            self.btn_rec.configure(text=self.pending_rec, bg="#2b303b", fg="#e6e6e6")
        except tk.TclError:
            pass

    def _on_escape(self, e=None):
        if self.capturing:
            self._cancel_capture()
            return "break"
        self.close()
        return "break"

    @staticmethod
    def _keysym_to_vk(keysym: str) -> int | None:
        ks = keysym or ""
        if 0 <= len(ks) <= 1 and ks.upper() in "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789":
            return ord(ks.upper())
        if ks.upper().startswith("F") and ks[1:].isdigit():
            n = int(ks[1:])
            if 1 <= n <= 24:
                return 0x6F + n
        return None

    def _on_key(self, e):
        if not self.capturing:
            return None
        ks = str(e.keysym or "")
        if ks in ("Escape",):
            self._cancel_capture()
            return "break"
        if ks in ("Shift_L", "Shift_R", "Control_L", "Control_R", "Alt_L", "Alt_R",
                  "Caps_Lock", "Super_L", "Super_R", "Win_L", "Win_R", "Meta_L", "Meta_R",
                  "ISO_Level3_Shift"):
            return None
        vk = self._keysym_to_vk(ks)
        if vk is None:
            self.var_error.set("仅支持 F1–F24、字母 A–Z、数字 0–9")
            return "break"
        st = int(getattr(e, "state", 0) or 0)
        mods = 0
        if st & 0x0004:
            mods |= MOD_CONTROL
        if st & 0x0001:
            mods |= MOD_SHIFT
        # Windows Tk：Alt 为 0x20000；0x0008 在本平台是 NumLock（Mod1 映射），不能当作 Alt
        if st & 0x00020000:
            mods |= MOD_ALT
        if not (0x70 <= vk <= 0x87) and mods == 0:
            self.var_error.set("字母/数字热键需搭配 Ctrl、Alt 或 Shift")
            return "break"
        text = hotkey_text(mods, vk)
        if self.capturing == "shot":
            if text == self.pending_rec:
                self.var_error.set("截图热键不能与录屏热键相同")
                return "break"
            self.pending_shot = text
        else:
            if text == self.pending_shot:
                self.var_error.set("录屏热键不能与截图热键相同")
                return "break"
            self.pending_rec = text
        self.capturing = None
        try:
            self.btn_shot.configure(text=self.pending_shot, bg="#2b303b", fg="#e6e6e6")
            self.btn_rec.configure(text=self.pending_rec, bg="#2b303b", fg="#e6e6e6")
        except tk.TclError:
            pass
        self.var_error.set("")
        return "break"

    def _restore_defaults(self):
        self.pending_shot = "F1"
        self.pending_rec = "F2"
        self.var_audio_sys.set(True)
        self.var_audio_mic.set(True)
        self.var_camera.set(True)
        self.capturing = None
        try:
            self.btn_shot.configure(text=self.pending_shot, bg="#2b303b", fg="#e6e6e6")
            self.btn_rec.configure(text=self.pending_rec, bg="#2b303b", fg="#e6e6e6")
        except tk.TclError:
            pass
        self.var_error.set("")

    def _save(self):
        if self.capturing:
            self._cancel_capture()
        if not parse_hotkey_text(self.pending_shot) or not parse_hotkey_text(self.pending_rec):
            self.var_error.set("热键格式无效")
            return
        if self.pending_shot == self.pending_rec:
            self.var_error.set("截图与录屏热键不能相同")
            return
        new_settings = {
            "hotkey_shot": self.pending_shot,
            "hotkey_rec": self.pending_rec,
            "audio_system": bool(self.var_audio_sys.get()),
            "audio_mic": bool(self.var_audio_mic.get()),
            "camera_pip": bool(self.var_camera.get()),
        }
        self.app.apply_settings(new_settings)
        self.close()

    def close(self):
        if self._closed:
            return
        self._closed = True
        try:
            self.win.grab_release()
        except tk.TclError:
            pass
        try:
            self.win.destroy()
        except tk.TclError:
            pass
        if getattr(self.app, "settings_dialog", None) is self:
            self.app.settings_dialog = None


# ==========================================================================
# 主程序
# ==========================================================================
class App:
    def __init__(self, initial_action: str | None = None):
        self.root = tk.Tk()
        self.root.withdraw()
        dpi = get_dpi()
        self.scale = max(1.0, dpi / 96.0)
        self.root.tk.call("tk", "scaling", dpi / 72.0)
        self.root.report_callback_exception = self._on_tk_error

        self.pins: list[Pin] = []
        self.overlay: ShotOverlay | None = None
        self._shot_job = None
        self._shot_esc_fid = None
        self.rec_select: RecSelectOverlay | None = None
        self.rec_countdown: RecCountdown | None = None
        self.recorder: ScreenRecorder | None = None
        self.rec_bar: RecControlBar | None = None
        self.rec_frame: RecFrameOverlay | None = None
        self._rec_job = None
        self._rec_seen_segments = 0
        self.settings_dialog: SettingsDialog | None = None
        self.events: "queue.Queue[int]" = queue.Queue()
        self._shutdown_done = False
        self.settings = load_settings()
        self.settings["hotkey_shot"] = self.settings.get("hotkey_shot", "F1")
        self.settings["hotkey_rec"] = self.settings.get("hotkey_rec", "F2")
        self.hotkey_prefs = build_hotkey_prefs(self.settings)
        self._tray_hotkeys = {
            "shot": self.settings["hotkey_shot"],
            "rec": self.settings["hotkey_rec"],
        }

        self.indexer = Indexer(DB_PATH)
        self._seen_index_gen = self.indexer.generation
        self.indexer.start()
        self.recent_paths: list[str] = self._load_recent()

        self.palette = Palette(self)

        self.hotkey_thread = HotkeyThread(self.events, self.hotkey_prefs)
        self.hotkey_thread.start()
        EventWatcher(self.events).start()
        self.tray = TrayIcon(self.events, self._tray_hotkeys)
        self.tray.start()
        self._hk_labels_synced = False

        self.root.after(40, self._poll)
        self.root.after(1500, self._warn_hotkey_failure)
        if initial_action == "--shot":
            self.root.after(700, self.take_screenshot)
        elif initial_action == "--find":
            self.root.after(350, self.palette.show)
        elif initial_action == "--record":
            self.root.after(700, self.toggle_recording)
        elif initial_action == "--settings":
            self.root.after(400, self.open_settings)

    # ---- 日志 / 错误 ----
    @staticmethod
    def _on_tk_error(exc, val, tb):
        logging.error("Tk 回调异常", exc_info=(exc, val, tb))

    # ---- 最近打开记录（Listary 风格） ----
    @staticmethod
    def _load_recent() -> list[str]:
        try:
            data = json.loads(RECENT_PATH.read_text(encoding="utf-8"))
            if isinstance(data, list):
                return [p for p in data if isinstance(p, str)]
        except (OSError, ValueError):
            pass
        return []

    def add_recent(self, path: str) -> None:
        if not path:
            return
        try:
            if path in self.recent_paths:
                self.recent_paths.remove(path)
            self.recent_paths.insert(0, path)
            del self.recent_paths[RECENT_MAX:]
            RECENT_PATH.parent.mkdir(parents=True, exist_ok=True)
            RECENT_PATH.write_text(json.dumps(self.recent_paths, ensure_ascii=False),
                                   encoding="utf-8")
        except OSError as e:
            logging.warning("保存最近打开记录失败 %s", e)

    def hotkey_text(self, hid: int) -> str:
        """实际生效的热键文本；热键线程还没注册完时先返回首选文本。"""
        actual = self.hotkey_thread.names.get(hid)
        if actual:
            return actual
        if hid == HK_SHOT_ID:
            return self.settings.get("hotkey_shot", "F1")
        if hid == HK_REC_ID:
            return self.settings.get("hotkey_rec", "F2")
        return HOTKEY_DEFAULT_TEXT.get(hid, "?")

    def _restart_hotkeys(self):
        old = self.hotkey_thread
        try:
            old.stop()
            old.join(timeout=1.2)
        except Exception:
            logging.exception("停止旧热键线程失败")
        self.hotkey_prefs = build_hotkey_prefs(self.settings)
        self.hotkey_thread = HotkeyThread(self.events, self.hotkey_prefs)
        self.hotkey_thread.start()
        self._hk_labels_synced = False

    def apply_settings(self, new_settings: dict):
        old = dict(self.settings)
        self.settings = dict(new_settings)
        save_settings(self.settings)
        self._tray_hotkeys["shot"] = self.settings.get("hotkey_shot", "F1")
        self._tray_hotkeys["rec"] = self.settings.get("hotkey_rec", "F2")
        hotkeys_changed = (
            old.get("hotkey_shot") != self.settings.get("hotkey_shot")
            or old.get("hotkey_rec") != self.settings.get("hotkey_rec")
        )
        if hotkeys_changed:
            self._restart_hotkeys()
        logging.info(
            "设置已保存 hotkey_shot=%s hotkey_rec=%s audio_system=%s audio_mic=%s camera_pip=%s",
            self.settings.get("hotkey_shot"), self.settings.get("hotkey_rec"),
            self.settings.get("audio_system"), self.settings.get("audio_mic"),
            self.settings.get("camera_pip"),
        )
        px, py = self.root.winfo_pointerxy()
        toast(self, "设置已保存" + ("，热键已更新" if hotkeys_changed else ""), px + 12, py + 16)
        if hotkeys_changed:
            self.root.after(900, self._warn_hotkey_failure)

    def open_settings(self):
        if self.settings_dialog is not None:
            try:
                self.settings_dialog.win.lift()
                self.settings_dialog.win.focus_force()
            except tk.TclError:
                self.settings_dialog = None
            return
        if self.overlay is not None or self.rec_select is not None or \
                self.rec_countdown is not None or self.recorder is not None:
            self._cursor_toast("当前正在截图或录屏，结束后再打开设置")
            return
        if self.palette.visible:
            self.palette.hide()
        try:
            self.settings_dialog = SettingsDialog(self, self.settings)
        except Exception:
            logging.exception("打开设置窗口失败")
            self.settings_dialog = None
            self._cursor_toast("打开设置窗口失败")

    def _warn_hotkey_failure(self):
        failed = list(self.hotkey_thread.failed)
        if failed:
            labels = {HK_SHOT_ID: "截图", HK_FIND_ID: "搜索", HK_REC_ID: "录屏"}
            names = []
            for hid, prefs in self.hotkey_thread.prefs:
                if hid in failed:
                    names.append(f"{labels.get(hid, hid)}（已尝试 " + "、".join(
                        hotkey_text(m, v) for m, v in prefs) + "）")
            msg = (
                "以下全局热键全部候选组合都注册失败（可能被其他程序占用）：\n  " + "\n  ".join(names)
                + "\n\n可在托盘右键菜单「设置热键与录屏…」里换一组快捷键，或用命令行：\n"
                + "  python snapseek.py --shot   /   --find   /   --record"
            )
            logging.warning(msg)
            try:
                from tkinter import messagebox
                messagebox.showwarning(APP_NAME, msg)
            except Exception:
                pass

    def _notify_saved_segments(self, rec: ScreenRecorder):
        segs = rec.saved_segments
        while self._rec_seen_segments < len(segs):
            i = self._rec_seen_segments + 1
            seg = segs[self._rec_seen_segments]
            self._rec_seen_segments = i
            if seg.get("error"):
                logging.warning("录屏分段 #%d 保存失败：%s", i, seg.get("error"))
                self._cursor_toast(f"第 {i} 段保存失败：{seg.get('error')}")
            else:
                logging.info("录屏分段 #%d 已保存 %s frames=%s", i, seg.get("path"), seg.get("frames"))
                name = Path(seg.get("path") or "?").name
                self._cursor_toast(f"第 {i} 段已保存（{seg.get('frames', 0)} 帧）：{name}")

    # ---- 事件轮询 ----
    def _poll(self):
        # 热键线程注册完成后，若面板正开着就刷新一次，让命令里的热键文本变成实际生效的组合
        if not self._hk_labels_synced and self.hotkey_thread.names:
            self._hk_labels_synced = True
            if HK_SHOT_ID in self.hotkey_thread.names:
                self._tray_hotkeys["shot"] = self.hotkey_thread.names[HK_SHOT_ID]
            if HK_REC_ID in self.hotkey_thread.names:
                self._tray_hotkeys["rec"] = self.hotkey_thread.names[HK_REC_ID]
            if self.palette.visible:
                self.palette.refresh(force=True)
        # 索引完成（启动扫描或目录监听增量更新）后，若搜索面板正开着且有输入，
        # 立即通知后台搜索线程重新查询，让新文件马上可见
        gen = self.indexer.generation
        if gen != self._seen_index_gen:
            self._seen_index_gen = gen
            if self.palette.visible and self.palette.entry.get().strip():
                try:
                    self.palette.refresh(force=True)
                except Exception:
                    logging.exception("索引更新后刷新搜索面板失败")
        try:
            self.palette.poll_results()
        except Exception:
            logging.exception("读取后台搜索结果失败")
        if self.recorder is not None:
            try:
                self._notify_saved_segments(self.recorder)
            except Exception:
                logging.exception("处理分段通知失败")
            if self.recorder.done.is_set():
                try:
                    self._finish_recording()
                except Exception:
                    logging.exception("收尾录屏失败")
        while True:
            try:
                ev = self.events.get_nowait()
            except queue.Empty:
                break
            try:
                self._handle_event(ev)
            except Exception:
                logging.exception("处理事件 %s 失败", ev)
        self.root.after(40, self._poll)

    def _handle_event(self, ev: int):
        if ev in (HK_SHOT_ID, 102):
            self.take_screenshot()
        elif ev in (HK_FIND_ID, 101):
            if self.overlay is None and self.rec_select is None and \
                    self.rec_countdown is None and self.recorder is None:
                self.palette.toggle()
        elif ev in (HK_REC_ID, 104):
            self.toggle_recording()
        elif ev == HK_SETTINGS_ID or ev == 105:
            self.open_settings()
        elif ev == 103:
            logging.info("收到退出事件")
            self.root.quit()

    # ---- 截图 ----
    def take_screenshot(self):
        if self.settings_dialog is not None:
            return
        if self.overlay is not None or self.rec_select is not None or \
                self.rec_countdown is not None or self.recorder is not None:
            return
        logging.info("进入截图流程")
        if getattr(self, "_shot_job", None) is not None:
            return  # 已有待执行截图，避免连按排多个定时器
        if self.palette.visible:
            # 搜索面板开着时先收起它，再等 60ms 抓屏以免把面板截进去；期间按 Esc 可取消
            self.palette.hide()
            self._shot_job = self.root.after(60, self._open_overlay)
            try:
                self._shot_esc_fid = self.root.bind_all("<Escape>", self._cancel_pending_shot)
            except tk.TclError:
                self._shot_esc_fid = None
        else:
            # 面板未打开时立即抓屏，不白白多等固定延迟
            self._open_overlay()

    def _unbind_shot_esc(self):
        fid = getattr(self, "_shot_esc_fid", None)
        self._shot_esc_fid = None
        if fid:
            try:
                self.root.unbind_all("<Escape>")
            except tk.TclError:
                pass
            try:
                self.root.deletecommand(fid)
            except tk.TclError:
                pass

    def _cancel_pending_shot(self, e=None):
        job = getattr(self, "_shot_job", None)
        if job is None:
            return None
        try:
            self.root.after_cancel(job)
        except tk.TclError:
            pass
        self._shot_job = None
        self._unbind_shot_esc()
        return "break"

    def _open_overlay(self):
        self._shot_job = None
        self._unbind_shot_esc()
        if self.overlay is not None:
            return
        try:
            ov = ShotOverlay(self)
            self.overlay = ov if ov.state != "closed" else None
        except Exception as e:
            logging.exception("截图失败")
            px, py = self.root.winfo_pointerxy()
            toast(self, f"截图失败：{e}", px + 12, py + 16)

    # ---- 录屏 ----
    def toggle_recording(self):
        """F2 / 托盘菜单 / --record 的统一入口：录制中则停止，选择/倒计时中则取消，否则开始选择区域。"""
        if self.settings_dialog is not None:
            return
        if self.recorder is not None:
            self.stop_recording()
            return
        if self.rec_countdown is not None:
            self.rec_countdown.cancel()
            return
        if self.rec_select is not None:
            self.rec_select._cancel()
            return
        if self.overlay is not None:
            return
        if getattr(self, "_rec_job", None) is not None:
            return
        if self.palette.visible:
            self.palette.hide()
            self._rec_job = self.root.after(60, self._open_rec_select)
        else:
            self._open_rec_select()

    def _open_rec_select(self):
        self._rec_job = None
        if self._shutdown_done or self.rec_select is not None or self.recorder is not None:
            return
        if self.overlay is not None:
            return
        if self.palette.visible:
            self.palette.hide()
            self._rec_job = self.root.after(60, self._open_rec_select)
            return
        try:
            self.rec_select = RecSelectOverlay(
                self, self._on_rec_rect_chosen, self._on_rec_select_cancelled)
        except Exception as e:
            logging.exception("打开录屏区域选择失败")
            self.rec_select = None
            self._cursor_toast(f"录屏启动失败：{e}")

    def _on_rec_select_cancelled(self):
        self.rec_select = None

    def _on_rec_rect_chosen(self, x: int, y: int, w: int, h: int):
        self.rec_select = None
        if self._shutdown_done or self.rec_countdown is not None or self.recorder is not None:
            return
        try:
            self.rec_countdown = RecCountdown(self, x, y, w, h, self._start_recorder)
        except Exception as e:
            logging.exception("创建录屏倒计时失败")
            self.rec_countdown = None
            self._cursor_toast(f"录屏启动失败：{e}")

    def _start_recorder(self, x: int, y: int, w: int, h: int):
        if self._shutdown_done or self.recorder is not None:
            return
        try:
            path = make_recording_path()
            opts = self.settings
            audio_sys = bool(opts.get("audio_system", True))
            audio_mic = bool(opts.get("audio_mic", True))
            camera_pip = bool(opts.get("camera_pip", True))
            rec = ScreenRecorder(
                x, y, w, h, path, fps=30,
                audio_system=audio_sys, audio_mic=audio_mic, camera_pip=camera_pip)
            self.recorder = rec
            self._rec_seen_segments = 0
            rec.start()
            self.rec_bar = RecControlBar(self, rec, (x, y, w, h))
            try:
                self.rec_frame = RecFrameOverlay(self, (x, y, w, h))
            except Exception:
                logging.exception("创建录屏边框失败")
                self.rec_frame = None
            logging.info(
                "开始录屏 region=(%s,%s,%s,%s) -> %s audio_system=%s audio_mic=%s camera_pip=%s frame=%s",
                x, y, w, h, path, audio_sys, audio_mic, camera_pip,
                self.rec_frame is not None)
        except Exception as e:
            logging.exception("启动录屏失败")
            self.recorder = None
            if self.rec_bar is not None:
                try:
                    self.rec_bar.close()
                except Exception:
                    pass
                self.rec_bar = None
            if self.rec_frame is not None:
                try:
                    self.rec_frame.close()
                except Exception:
                    pass
                self.rec_frame = None
            self._cursor_toast(f"录屏启动失败：{e}")

    def stop_recording(self):
        rec = self.recorder
        if rec is None:
            return
        rec.stop()
        if self.rec_bar is not None:
            self.rec_bar.set_stopping()

    def split_recording(self):
        rec = self.recorder
        if rec is None or rec.done.is_set():
            return
        rec.split()
        logging.info("请求切换录屏分段 -> 第 %d 段", rec.segment_no + 1)

    def _finish_recording(self):
        rec = self.recorder
        self.recorder = None
        try:
            if rec is not None:
                self._notify_saved_segments(rec)
        except Exception:
            logging.exception("处理分段通知失败")
        if self.rec_bar is not None:
            try:
                self.rec_bar.close()
            except Exception:
                logging.exception("关闭录屏控制条失败")
            self.rec_bar = None
        if self.rec_frame is not None:
            try:
                self.rec_frame.close()
            except Exception:
                logging.exception("关闭录屏边框失败")
            self.rec_frame = None
        if rec is None:
            return
        if rec.error:
            logging.warning("录屏失败：%s", rec.error)
            self._cursor_toast(f"录屏失败：{rec.error}")
        elif rec.output_path:
            logging.info("录屏已保存 %s frames=%s segments=%s",
                         rec.output_path, rec.last_segment_frames, rec.segment_no)
            name = Path(rec.output_path).name
            extra = f"，共 {rec.segment_no} 段" if rec.segment_no > 1 else ""
            self._cursor_toast(
                f"录屏已保存（{rec.last_segment_frames} 帧{extra}）：{name}")
        else:
            n_seg = len(rec.saved_segments)
            logging.info("录屏已保存（无最后一段输出），已保存分段=%s", n_seg)
            self._cursor_toast(f"录屏已保存（共 {n_seg} 段）")

    def create_pin(self, rgb: bytes, w: int, h: int, x: int, y: int, png: bytes | None = None):
        if png is None:
            png = rgb_to_png(rgb, w, h)
        pin = Pin(self, rgb, w, h, x, y, png)
        self.pins.append(pin)
        ok = copy_rgb_to_clipboard(rgb, w, h, png)
        msg = f"已贴图并复制到剪贴板（{w}×{h}）" if ok else f"已贴图，但复制到剪贴板失败（{w}×{h}）"
        toast(self, msg, x, y + h + 8)

    def _cursor_toast(self, text: str):
        px, py = self.root.winfo_pointerxy()
        toast(self, text, px + 12, py + 16)

    def shutdown(self):
        """有序关闭界面资源：取消待执行截图、关闭截图遮罩/搜索面板/贴图，并停止搜索线程。"""
        if self._shutdown_done:
            return
        self._shutdown_done = True
        if self.settings_dialog is not None:
            try:
                self.settings_dialog.close()
            except Exception:
                pass
            self.settings_dialog = None
        job = getattr(self, "_shot_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self._shot_job = None
        try:
            self._unbind_shot_esc()
        except Exception:
            logging.exception("释放截图快捷键失败")
        job = getattr(self, "_rec_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self._rec_job = None
        if self.rec_select is not None:
            try:
                self.rec_select.close()
            except Exception:
                logging.exception("关闭录屏选区失败")
            self.rec_select = None
        if self.rec_countdown is not None:
            try:
                self.rec_countdown.cancel()
            except Exception:
                logging.exception("关闭录屏倒计时失败")
            self.rec_countdown = None
        rec = self.recorder
        if rec is not None:
            try:
                rec.stop()
                rec.join(timeout=4.0)
            except Exception:
                logging.exception("停止录屏失败")
            self.recorder = None
        if self.rec_bar is not None:
            try:
                self.rec_bar.close()
            except Exception:
                logging.exception("关闭录屏控制条失败")
            self.rec_bar = None
        if self.rec_frame is not None:
            try:
                self.rec_frame.close()
            except Exception:
                logging.exception("关闭录屏边框失败")
            self.rec_frame = None
        ov = self.overlay
        self.overlay = None
        if ov is not None:
            try:
                ov._close()
            except Exception:
                logging.exception("关闭截图遮罩失败")
        try:
            self.palette.close()
        except Exception:
            logging.exception("关闭搜索面板失败")
        for pin in list(self.pins):
            try:
                pin.close()
            except Exception:
                logging.exception("关闭贴图窗口失败")

    def run(self):
        try:
            self.root.mainloop()
        finally:
            try:
                self.shutdown()
            except Exception:
                logging.exception("关闭界面资源失败")
            try:
                self.indexer.stop()
            except Exception:
                pass
            try:
                self.tray.stop()
            except Exception:
                pass
            try:
                self.root.destroy()
            except tk.TclError:
                pass
            logging.info("主循环结束")


# ==========================================================================
# 组件自检
# ==========================================================================
def selftest() -> int:
    global RECENT_PATH, SETTINGS_PATH
    # 1) PNG 编码 + Tk 解码
    w, h = 64, 40
    buf = bytearray(w * h * 3)
    for y in range(h):
        for x in range(w):
            i = (y * w + x) * 3
            buf[i], buf[i + 1], buf[i + 2] = x * 4, y * 6, 128
    rgb = bytes(buf)
    png = rgb_to_png(rgb, w, h)
    root = tk.Tk()
    root.withdraw()
    img = tk.PhotoImage(data=png)
    assert (img.width(), img.height()) == (w, h), "PNG 解码尺寸不符"
    root.destroy()
    print(f"[1] PNG 编码 / Tk 解码 OK（{len(png)} 字节）")

    # 2) GDI 抓屏
    x0, y0, vw, vh = virtual_screen()
    gw, gh = min(vw, 320), min(vh, 200)
    g = grab_rgb(x0, y0, gw, gh)
    assert len(g) == gw * gh * 3
    print(f"[2] GDI 抓屏 OK：虚拟屏幕 {vw}x{vh} @({x0},{y0})")

    # 3) 裁剪
    c = crop_rgb(rgb, w, 10, 8, 20, 12)
    assert len(c) == 20 * 12 * 3
    assert c[:3] == rgb[(8 * w + 10) * 3:(8 * w + 10) * 3 + 3]
    assert rgb_to_ppm(c, 20, 12).startswith(b"P6\n20 12\n255\n")
    sc = scale_rgb_smooth(c, 20, 12, 40, 24)
    assert len(sc) == 40 * 24 * 3
    assert all(abs(sc[i] - c[i]) <= 8 for i in range(3))  # 左上角插值后仍接近原色
    print("[3] 裁剪 / PPM / GDI 平滑缩放 OK")

    # 4) 索引 / 搜索 / 增量更新 / 删除清理
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p / "alpha_report.txt").write_text("x", encoding="utf-8")
        (p / "docs").mkdir()
        (p / "docs" / "beta_plan.md").write_text("y", encoding="utf-8")
        db = p / "test_index.db"
        idx = Indexer(db, roots=[str(p)])
        idx._worker(False)
        s = Searcher(db)
        r1 = s.search("report")
        assert any(x[0] == "alpha_report.txt" for x in r1), r1
        r2 = s.search("beta plan")
        assert len(r2) == 1 and r2[0][0] == "beta_plan.md", r2
        assert s.search("zzz_no_such") == []
        # 新增文件 + 修改目录 mtime -> 增量扫描应能发现
        (p / "docs" / "gamma.log").write_text("z", encoding="utf-8")
        os.utime(p / "docs", (time.time() + 5, time.time() + 5))
        idx._worker(False)
        r3 = s.search("gamma")
        assert len(r3) == 1, r3
        assert any(x[0] == "alpha_report.txt" for x in s.search("alpha"))
        # 删除文件 -> 再次增量扫描后应消失
        (p / "docs" / "gamma.log").unlink()
        os.utime(p / "docs", (time.time() + 10, time.time() + 10))
        idx._worker(False)
        assert s.search("gamma") == [], "删除的文件仍留在索引中"
        # 内存快照快速路径：结果应与 SQLite 路径一致，缓存/大小写查询正常
        s.search("alpha")          # 先同步一次 data_version
        s.warm_sync()
        assert s._mem is not None, "内存快照未构建"
        mem_rows = s._mem_search(s._mem, "alpha", 60)
        sql_rows = s._sql_search(s.conn, "alpha", 60)
        assert [x[0] for x in mem_rows] == [x[0] for x in sql_rows] == ["alpha_report.txt"], (mem_rows, sql_rows)
        s._cache.clear()
        s._cache_order.clear()
        assert s.search("alpha") == mem_rows, "内存快照路径结果异常"
        assert s.search("ALPHA") == mem_rows, "大写查询异常"
        assert s.search("gamma") == [], "已删除文件仍被搜到"
        assert [x[0] for x in s.search("beta plan")] == ["beta_plan.md"], "多关键词 SQL 路径异常"
        s._cache.clear()
        s._cache_order.clear()
        mixed = s.search("beta p")
        assert [x[0] for x in mixed] == ["beta_plan.md"], f"长词+短词内存查询异常：{mixed}"
        s.close()
        print(f"[4] 索引 / 搜索 / 增量更新 / 删除清理 OK：report -> {r1[0][1]}（含内存快照一致性）")

    # 4c) 候选数量超过单次上限时，精确/前缀匹配仍须优先返回（不被模糊候选淹没）
    with tempfile.TemporaryDirectory() as td_p:
        proot = Path(td_p)
        (proot / "common.txt").write_text("exact", encoding="utf-8")
        (proot / "common_prefix.txt").write_text("prefix", encoding="utf-8")
        pdb = proot / "prefix.db"
        pidx = Indexer(pdb, roots=[str(proot)])
        pidx._worker(False)
        pconn = sqlite3.connect(pdb)
        pconn.executemany(
            "INSERT INTO files(parent,name,name_lower,is_dir,size,mtime) VALUES (?,?,?,?,?,?)",
            [(str(proot), f"bulk_{i:04d}_common.txt", f"bulk_{i:04d}_common.txt", 0, 0, 0) for i in range(1200)],
        )
        pconn.commit()
        plan = " ".join(str(r[3]) for r in pconn.execute(
            "EXPLAIN QUERY PLAN SELECT id FROM files WHERE name_lower >= ? AND name_lower < ? ORDER BY length(name_lower) LIMIT 20",
            ("common", "common\U0010ffff"),
        ).fetchall())
        assert "idx_files_name_lower" in plan, f"前缀查询未走索引：{plan}"
        pconn.close()
        ps = Searcher(pdb)
        ps.warm_sync()
        pm = [x[0] for x in ps._mem_search(ps._mem, "common", 20)]
        pq = [x[0] for x in ps._sql_search(ps.conn, "common", 20)]
        assert pm[:2] == ["common.txt", "common_prefix.txt"], f"内存路径精确/前缀未置顶：{pm[:5]}"
        assert pq[:2] == ["common.txt", "common_prefix.txt"], f"SQL 路径精确/前缀未置顶：{pq[:5]}"
        ps.close()
        print("[4c] 超 800 候选时精确/前缀匹配优先 OK（索引范围查询生效）")

    # 4b) 目录监听：运行期间新增 / 删除文件无需重启即可搜索
    with tempfile.TemporaryDirectory() as td_w:
        wroot = Path(td_w) / "root"
        wroot.mkdir()
        (wroot / "base_watch.txt").write_text("x", encoding="utf-8")
        wdb = Path(td_w) / "watch.db"
        widx = Indexer(wdb, roots=[str(wroot)])
        ws = Searcher(wdb)
        ws._last_warm = time.time() + 30  # 自检不启动后台快照线程，避免临时目录清理竞争
        widx.start(False)
        try:
            deadline = time.time() + 6
            while widx.state.get("phase") != "done" and time.time() < deadline:
                time.sleep(0.02)
            assert widx.state.get("phase") == "done", "目录监听测试初始索引未完成"
            wf = wroot / "watch_new_file.txt"
            wf.write_text("z", encoding="utf-8")
            deadline = time.time() + 5
            while time.time() < deadline:
                if any(x[0] == "watch_new_file.txt" for x in ws.search("watch_new_file")):
                    break
                time.sleep(0.05)
            else:
                raise AssertionError("目录监听未捕获新增文件")
            wf.unlink()
            deadline = time.time() + 5
            while time.time() < deadline:
                if not ws.search("watch_new_file"):
                    break
                time.sleep(0.05)
            else:
                raise AssertionError("目录监听未捕获删除文件")
        finally:
            widx.stop()
            ws.close()
        print("[4b] 目录监听增量更新 OK（新增 / 删除文件免重启即时生效）")

    # 5) junction（重解析点）必须跳过，否则会顺环重复索引
    with tempfile.TemporaryDirectory() as td2:
        p2 = Path(td2)
        (p2 / "a.txt").write_text("x", encoding="utf-8")
        (p2 / "sub").mkdir()
        (p2 / "sub" / "b.txt").write_text("y", encoding="utf-8")
        j = subprocess.run(["cmd", "/c", "mklink", "/J", str(p2 / "loop_link"), str(p2)],
                           capture_output=True)
        if j.returncode == 0:
            db2 = p2 / "t2.db"
            idx2 = Indexer(db2, roots=[str(p2)])
            idx2._worker(False)
            s2 = Searcher(db2)
            assert s2.search("loop_link") == [], "junction 未被跳过"
            names = [x[0] for x in s2.search("b.txt")]
            assert "b.txt" in names, names
            total = idx2.state.get("count", 0)
            assert total < 20, f"junction 导致索引膨胀：{total}"
            s2.close()
            print(f"[5] junction 重解析点跳过 OK（临时目录条目 {total}）")
        else:
            print("[5] 跳过 junction 测试（mklink 不可用）")
    # 6) 图像变换（镜像 / 旋转）
    tw, th_ = 3, 2
    src = bytes([1, 2, 3, 4, 5, 6, 7, 8, 9,
                 10, 11, 12, 13, 14, 15, 16, 17, 18])
    assert flip_h(src, tw, th_) == bytes([7, 8, 9, 4, 5, 6, 1, 2, 3,
                                          16, 17, 18, 13, 14, 15, 10, 11, 12]), "flip_h"
    assert flip_v(src, tw, th_) == src[9:] + src[:9], "flip_v"
    rot, rw, rh = rotate90_cw(src, tw, th_)
    assert (rw, rh) == (2, 3), (rw, rh)
    assert rot[(0 * rw + 1) * 3:(0 * rw + 1) * 3 + 3] == bytes([1, 2, 3]), "rotate 左上应到右上"
    assert rot[0:3] == bytes([10, 11, 12]), "rotate 左对应到左上"
    assert rot[(2 * rw + 1) * 3:(2 * rw + 1) * 3 + 3] == bytes([7, 8, 9]), "rotate 右上应到右下"
    assert rot[(2 * rw + 0) * 3:(2 * rw + 0) * 3 + 3] == bytes([16, 17, 18]), "rotate 右下应到左下"
    print("[6] 图像翻转 / 旋转 OK")

    # 7) 标注光栅化
    W, H = 60, 40
    base = bytes([10, 10, 10]) * (W * H)
    b1 = bytearray(base)
    rasterize_shape(b1, W, H, {"tool": "rect", "color": "#ff0000", "width": 3,
                               "x0": 5, "y0": 5, "x1": 40, "y1": 25})
    assert tuple(b1[(5 * W + 20) * 3:(5 * W + 20) * 3 + 3]) == (255, 0, 0), "矩形边未着色"
    assert tuple(b1[(15 * W + 20) * 3:(15 * W + 20) * 3 + 3]) == (10, 10, 10), "矩形内部不应填充"
    b2 = bytearray(base)
    rasterize_shape(b2, W, H, {"tool": "ellipse", "color": "#00ff00", "width": 3,
                               "x0": 10, "y0": 10, "x1": 50, "y1": 30})
    green = sum(1 for i in range(0, len(b2), 3) if b2[i + 1] == 255 and b2[i] == 0)
    assert green > 60, green
    assert tuple(b2[(20 * W + 30) * 3:(20 * W + 30) * 3 + 3]) == (10, 10, 10), "椭圆内部不应填充"
    b_arrow = bytearray(base)
    rasterize_shape(b_arrow, W, H, {"tool": "arrow", "color": "#0000ff", "width": 3,
                                    "x0": 5, "y0": 30, "x1": 45, "y1": 10})
    blue = sum(1 for i in range(0, len(b_arrow), 3) if b_arrow[i + 2] == 255 and b_arrow[i] == 0)
    assert blue > 50, blue
    b_line = bytearray(base)
    rasterize_shape(b_line, W, H, {"tool": "line", "color": "#00ffff", "width": 3,
                                   "x0": 5, "y0": 30, "x1": 45, "y1": 10})
    cyan = sum(1 for i in range(0, len(b_line), 3)
               if b_line[i + 1] > 200 and b_line[i + 2] > 200)
    assert cyan > 50, cyan
    b3 = bytearray(base)
    rasterize_shape(b3, W, H, {"tool": "marker", "color": "#ffff00", "width": 10,
                               "pts": [10, 10, 40, 10]})
    px = tuple(b3[(10 * W + 25) * 3:(10 * W + 25) * 3 + 3])
    assert 100 < px[0] < 250 and px[1] > 100 and px[2] < 10, f"荧光笔应为半透明混合：{px}"
    b_pen = bytearray(base)
    rasterize_shape(b_pen, W, H, {"tool": "pen", "color": "#ffffff", "width": 3,
                                  "pts": [5, 5, 15, 5, 25, 5]})
    assert tuple(b_pen[(5 * W + 15) * 3:(5 * W + 15) * 3 + 3]) == (255, 255, 255), "画笔未着色"
    b4 = bytearray()
    for yy in range(H):
        for xx in range(W):
            v = 255 if (xx + yy) % 2 else 0
            b4.extend((v, v, v))
    rasterize_shape(b4, W, H, {"tool": "mosaic", "color": "#ffffff",
                               "x0": 12, "y0": 12, "x1": 23, "y1": 23})
    blk = set(b4[(12 * W + 12) * 3:(12 * W + 23) * 3:3])
    assert len(blk) == 1, f"马赛克块应被均色覆盖：{blk}"
    # 文字标注：GDI 遮罩应把文字笔画范围内的像素染成选定颜色
    b5 = bytearray(bytes([20, 20, 20]) * (W * H))
    tw_, th_ = measure_text_px("A", ANN_TEXT_SIZE)
    assert tw_ > 0 and th_ > 0, (tw_, th_)
    rasterize_shape(b5, W, H, {"tool": "text", "color": "#ff0000", "x": 2, "y": 2,
                               "text": "A", "size": ANN_TEXT_SIZE})
    red_n = sum(1 for i in range(0, len(b5), 3) if b5[i] > 120 and b5[i + 1] < 80)
    assert red_n > 10, f"文字未被着色：{red_n}"
    # 橡皮擦命中判定（不依赖 Tk 窗口）
    assert ShotOverlay._shape_hit({"tool": "rect", "x0": 5, "y0": 5, "x1": 40, "y1": 25}, 20, 5, 4)
    assert not ShotOverlay._shape_hit({"tool": "rect", "x0": 5, "y0": 5, "x1": 40, "y1": 25}, 20, 60, 4)
    assert ShotOverlay._shape_hit({"tool": "pen", "pts": [5, 5, 15, 5, 25, 5], "width": 3}, 15, 9, 4)
    assert not ShotOverlay._shape_hit({"tool": "pen", "pts": [5, 5, 15, 5, 25, 5], "width": 3}, 15, 20, 4)
    assert ShotOverlay._shape_hit({"tool": "line", "x0": 5, "y0": 30, "x1": 45, "y1": 10,
                                   "width": 3}, 25, 20, 4)
    assert not ShotOverlay._shape_hit({"tool": "line", "x0": 5, "y0": 30, "x1": 45, "y1": 10,
                                       "width": 3}, 5, 10, 4)
    print("[7] 标注光栅化 OK（矩形/椭圆/直线/箭头/画笔/荧光笔/马赛克/文字/橡皮擦命中）")

    # 8) 计算器 / CF_HDROP
    assert calc_lookup("1+2*3") == "7"
    assert calc_lookup("(1+2)*3") == "9"
    assert calc_lookup("0.1+0.2") == "0.3"
    assert calc_lookup("-4/2") == "-2"
    assert calc_lookup("1/0") is None
    assert calc_lookup("__import__('os')") is None
    assert calc_lookup("abc") is None
    assert calc_lookup("123") is None
    assert calc_lookup("2**999") is None
    df = build_dropfiles([r"C:\a.txt", r"D:\b"])
    assert struct.unpack_from("<I", df, 0)[0] == 20 and struct.unpack_from("<I", df, 16)[0] == 1
    assert df[20:].decode("utf-16-le") == "C:\\a.txt\0D:\\b\0\0"
    assert fuzzy_match("chr", "Google Chrome") and not fuzzy_match("chr", "Firefox")
    print("[8] 计算器 / CF_HDROP / 模糊匹配 OK")

    # 9) 最近打开记录（临时路径，不污染真实数据）
    old_recent = RECENT_PATH
    with tempfile.TemporaryDirectory() as td3:
        RECENT_PATH = Path(td3) / "recent.json"
        app_dummy = App.__new__(App)
        app_dummy.recent_paths = App._load_recent()
        for i in range(25):
            app_dummy.add_recent(f"C:/tmp/f{i}.txt")
        app_dummy.add_recent("C:/tmp/f5.txt")
        assert app_dummy.recent_paths[0] == "C:/tmp/f5.txt"
        assert len(app_dummy.recent_paths) == RECENT_MAX
        assert App._load_recent() == app_dummy.recent_paths
    RECENT_PATH = old_recent
    print("[9] 最近打开记录 OK")

    # 10) 系统托盘图标：自绘 ICO 生成 + LoadImage 加载
    with tempfile.TemporaryDirectory() as td4:
        ico = Path(td4) / "tray.ico"
        _write_tray_ico(ico)
        data = ico.read_bytes()
        assert data[:6] == struct.pack("<HHH", 0, 1, 1), "ICO 头不对"
        assert len(data) > 32 * 32 * 4, "ICO 数据过短"
        him = user32.LoadImageW(None, str(ico), IMAGE_ICON, 32, 32, LR_LOADFROMFILE)
        assert him, f"LoadImage 失败 err={ctypes.get_last_error()}"
        user32.DestroyIcon.argtypes = [c_void]
        user32.DestroyIcon(him)
    print("[10] 托盘图标 ICO 生成 / 加载 OK")

    # 11) 录屏引擎：GDI 抓屏 -> Media Foundation H.264/MP4，含暂停/继续、分段与临时文件改名
    with tempfile.TemporaryDirectory() as td5:
        x0, y0, vw, vh = virtual_screen()
        rw, rh = min(320, vw), min(200, vh)
        out = Path(td5) / "selftest_rec.mp4"
        rec = ScreenRecorder(x0, y0, rw, rh, out, fps=15, bitrate=500_000)
        rec.start()
        time.sleep(0.25)
        rec.pause()
        time.sleep(0.15)
        rec.resume()
        time.sleep(0.25)
        rec.split()
        time.sleep(0.35)
        rec.stop()
        rec.join(timeout=12.0)
        assert not rec.is_alive(), "录屏线程未结束"
        assert rec.error is None, f"录屏自检失败：{rec.error}"
        assert rec.segment_no >= 2 and len(rec.saved_segments) >= 1, "分段录制未生成第一段"
        assert rec.output_path and Path(rec.output_path).exists(), f"最后分段未保存：{rec.output_path}"
        for p in [Path(rec.saved_segments[0]["path"]), Path(rec.output_path)]:
            data = p.read_bytes()
            assert len(data) > 500 and data[4:8] == b"ftyp", f"MP4 文件异常 {p} len={len(data)}"
            assert not p.with_name(p.stem + ".tmp.mp4").exists(), "临时文件未改名"
        assert rec.frames >= 5, f"录制帧数过少：{rec.frames}"
        print(f"[11] 录屏引擎 OK：{rw}x{rh} H.264 MP4，{rec.frames} 帧 / {rec.segment_no} 段（暂停/继续/分段正常）")

    # 12) 音频采集格式转换 + AAC 音轨编码（合成 PCM，不依赖真实声卡）
    fc = _PcmConverter(2, 48000, 32, True, 8)
    raw_f = array.array("f", [0.25] * (480 * 2)).tobytes()
    pcm = fc.feed(raw_f, 480)
    assert len(pcm) == 480 * 4, f"float32 转换长度异常 {len(pcm)}"
    vals = array.array("h")
    vals.frombytes(pcm[:8])
    assert abs(vals[0] - 8192) <= 2, f"float32 转换数值异常 {vals[0]}"
    fc2 = _PcmConverter(1, 44100, 16, False, 2)
    raw_i = array.array("h", [1000] * 441).tobytes()
    pcm2 = fc2.feed(raw_i, 441)
    assert len(pcm2) % 4 == 0 and 475 * 4 <= len(pcm2) <= 481 * 4, f"44.1k 单声道重采样长度异常 {len(pcm2)}"
    assert _mix_pcm(pcm, pcm)
    with tempfile.TemporaryDirectory() as td6:
        out_a = Path(td6) / "aac_test.mp4"
        _hr_check(ole32.CoInitializeEx(None, 2), "selftest CoInitializeEx")
        mf_started = False
        try:
            _hr_check(mfplat.MFStartup(MF_VERSION, MFSTARTUP_FULL), "selftest MFStartup")
            mf_started = True
            mrec = _MfRecorder(out_a, 64, 48, fps=10, bitrate=200_000, audio=True)
            mrec.open()
            frame64 = bytes([30, 60, 90, 255]) * (64 * 48)
            for i in range(10):
                mrec.write(frame64, i / 10.0, 1 / 10.0)
                chunk = (array.array("h", [2000, -2000] * 960)).tobytes()
                mrec.write_audio(chunk, i * 0.02, 960)
            mrec.close()
        finally:
            if mf_started:
                mfplat.MFShutdown()
            ole32.CoUninitialize()
        data = out_a.read_bytes()
        assert len(data) > 500 and data[4:8] == b"ftyp", "AAC MP4 文件异常"
        assert b"mp4a" in data and b"avc1" in data, "AAC MP4 缺少音轨或视频轨"
        aac_size = len(data)
    live_msg = "live loopback 未检测（自检不做）"
    co_live = False
    try:
        hr_co = ole32.CoInitializeEx(None, 2)
        co_live = hr_co in (0, 1)
        cap = _WasapiCapture(True).open()
        try:
            time.sleep(0.12)
            live = cap.read_pcm()
            assert len(live) % 4 == 0 and len(live) > 0, f"loopback 采集异常 {len(live)}"
            live_msg = f"live loopback {len(live) // 4} 帧"
        finally:
            cap.close()
    except Exception as e:
        live_msg = f"live loopback 跳过（{e}）"
    finally:
        if co_live:
            ole32.CoUninitialize()
    print(f"[12] 音频转换 / AAC 音轨 OK：合成 MP4 {aac_size} 字节，{live_msg}")

    # 13) 摄像头画中画合成 + 摄像头枚举容错
    bg = bytearray(320 * 200 * 4)
    cam_frame = (bytes([0, 0, 255, 255]) * (64 * 48), 64, 48, time.perf_counter())
    scaler = _BgraScaler()
    try:
        ok = _composite_pip(bg, 320, 200, cam_frame, scaler)
        assert ok, "摄像头画中画合成失败"
        idx = (150 * 320 + 260) * 4
        assert bg[idx + 2] > 200 and bg[idx] < 40, f"画中画颜色异常 {tuple(bg[idx:idx+4])}"
        bidx = (116 * 320 + 210) * 4
        assert bg[bidx] > 200 and bg[bidx + 1] > 200, f"画中画边框缺失 {tuple(bg[bidx:bidx+4])}"
    finally:
        scaler.close()
    cam = CameraCapture()
    cam.start()
    cam.join(timeout=1.0)
    if cam.is_alive():
        cam.stop()
        cam.join(timeout=1.5)
    assert not cam.is_alive(), "摄像头采集线程未及时退出"
    print(f"[13] 摄像头画中画 OK：合成/缩放正常，枚举检查={'有设备' if cam.available else '未检测到设备（已优雅跳过）'}")

    # 14) 快捷键解析与设置保存/加载
    assert parse_hotkey_text("F1") == (0, VK_F1)
    assert parse_hotkey_text("Ctrl+Alt+S") == (MOD_CONTROL | MOD_ALT, ord("S"))
    assert parse_hotkey_text("A") is None and parse_hotkey_text("bad+key") is None
    m, v = parse_hotkey_text("Ctrl+Shift+F6")
    assert hotkey_text(m, v) == "Ctrl+Shift+F6"
    hp = build_hotkey_prefs({"hotkey_shot": "Ctrl+Alt+P", "hotkey_rec": "F6"})
    assert hp[0][1][0] == (MOD_CONTROL | MOD_ALT | MOD_NOREPEAT, ord("P"))
    assert hp[2][1][0] == (MOD_NOREPEAT, 0x75)
    old_settings_path = SETTINGS_PATH
    with tempfile.TemporaryDirectory() as td7:
        SETTINGS_PATH = Path(td7) / "settings.json"
        test_settings = {
            "hotkey_shot": "Ctrl+Alt+P", "hotkey_rec": "F6",
            "audio_system": False, "audio_mic": True, "camera_pip": False,
        }
        assert save_settings(test_settings)
        loaded = load_settings()
        assert loaded == test_settings, (loaded, test_settings)
    SETTINGS_PATH = old_settings_path
    print("[14] 热键解析 / 设置持久化 OK")
    print("SELFTEST PASS")
    return 0


# ==========================================================================
# 入口
# ==========================================================================
def main() -> int:
    enable_dpi_awareness()
    args = sys.argv[1:]
    if "--selftest" in args:
        return selftest()

    action = None
    for a in ("--shot", "--find", "--record", "--settings", "--quit"):
        if a in args:
            action = a

    # 日志（pythonw 无控制台，出问题看 %LOCALAPPDATA%\SnapSeek\snapseek.log）
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        logging.basicConfig(
            filename=str(LOG_PATH), level=logging.INFO,
            format="%(asctime)s %(levelname)s %(message)s",
        )
    except OSError:
        pass

    mutex = acquire_single_instance()
    if mutex is None:
        # 已有实例：把动作通过命名事件交给它
        if action == "--quit":
            signal_event(EV_QUIT)
        elif action == "--shot":
            signal_event(EV_SHOT)
        elif action == "--record":
            signal_event(EV_REC)
        elif action == "--settings":
            signal_event(EV_SETTINGS)
        else:
            signal_event(EV_SHOW)
        return 0
    if action == "--quit":
        return 0  # 本来就没有实例在运行

    logging.info("启动 %s action=%s", APP_NAME, action)
    app = App(initial_action=action)
    app.run()
    return 0


if __name__ == "__main__":
    sys.exit(main())