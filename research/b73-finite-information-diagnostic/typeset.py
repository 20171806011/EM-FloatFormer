"""Optional PDF typesetting, using Python package typst 0.15.2 and Noto CJK fonts."""
from pathlib import Path
import typst
root=Path(__file__).resolve().parent
try:
    data,notes=typst.compile_with_warnings(str(root/'B73-F1.typ'),root=str(root),format='pdf',font_paths=['/usr/share/fonts/opentype/noto'])
except typst.TypstError as err:
    raise SystemExit(err.diagnostic[:4500])
(root/'B73-F1.pdf').write_bytes(data)
print(len(data),'bytes,',len(notes),'warnings')
for w in notes[:6]: print(getattr(w,'diagnostic',str(w)))
