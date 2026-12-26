"""排版可选，证书无需第三方包。Python typst 0.15.2，PyMuPDF。"""
from pathlib import Path
import sys, time, os, argparse
root=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('--typst-root',type=Path)
ap.add_argument('--preview',action='store_true')
op=ap.parse_args()
if op.typst_root:sys.path.insert(0,str(op.typst_root.resolve()))
os.environ['RAYON_NUM_THREADS']='1'
import typst,fitz
source=root/'report'/'A72_D4.typ'
out=root/'A72_D4.pdf'
try:
    doc,warnings=typst.compile_with_warnings(str(source),root=str(source.parent),pretty=True)
except Exception as e:
    print(str(e),getattr(e,'diagnostic',''))
    raise
for w in warnings:print(str(w),getattr(w,'diagnostic',''))
out.write_bytes(doc)
f=fitz.open(out)
print('PDF pages',len(f),'bytes',len(doc),'warnings',len(warnings))
for i,page in enumerate(f,1):
    blocks=[b for b in page.get_text('blocks') if 46<b[1]<790]
    if blocks:print(i,len(page.get_text()),'body bounds',*(round(b,1) for b in (min(z[0] for z in blocks),min(z[1] for z in blocks),max(z[2] for z in blocks),max(z[3] for z in blocks))),blocks[0][4][:16].strip(),blocks[-1][4][-28:].strip())
    if op.preview:
        (root/'preview').mkdir(exist_ok=True)
        page.get_pixmap(matrix=fitz.Matrix(1.23,1.23)).save(root/'preview'/('page%d.png'%i))
print('typesetting CPU',time.process_time())
