#!/usr/bin/env python3
"""可选的 PDF 排版命令。普通算例与复算脚本不需要安装排版软件。"""
from pathlib import Path
import os
import sys

root = Path(__file__).resolve().parent
local = root/"typesetter"
if local.is_dir():
    sys.path.insert(0,str(local))
try:
    import typst
except ModuleNotFoundError:
    raise SystemExit("此命令需安装 Python 的 typst 排版包。也可直接运行 typst compile EM-FloatFormer-B.typ")

os.chdir(root)
src = "EM-FloatFormer-B.typ"
fonts = ["/usr/share/fonts/opentype/noto"]
paths = [path for path in fonts if Path(path).is_dir()]
try:
    payload, warnings = typst.compile_with_warnings(src,root=str(root),format="pdf",font_paths=paths)
    Path(src).with_suffix(".pdf").write_bytes(payload)
    print("PDF",len(payload),"bytes,",len(warnings),"warnings")
    for w in warnings[:12]:
        print(getattr(w,"diagnostic",str(w)))
except typst.TypstError as err:
    raise SystemExit(err.diagnostic[:8000])

