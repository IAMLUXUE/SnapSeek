@echo off
rem Launch SnapSeek from source (pythonw, no console window)
where pythonw >nul 2>nul
if %errorlevel%==0 (
    start "" pythonw "%~dp0snapseek.py"
) else (
    echo pythonw not found. Install Python 3.11 and add it to PATH.
    pause
)
