"""Optional local PDF rebuild, independent from the certificate replay.
Requires Pandoc 3, XeLaTeX, and Noto CJK Simplified Chinese fonts.
On a normal TeX installation run python3 -B repro/build_pdf.py .
For a minimal unpacked Debian TeX distribution use --local-format.
"""
from pathlib import Path
import argparse,os,re,subprocess,shutil

root=Path(__file__).resolve().parents[1]
build=root/'build'

def pandoc(src):
    return subprocess.run(['pandoc','-f','markdown+tex_math_dollars','-t','latex','--wrap=none'],
        input=src,capture_output=True,encoding='utf-8',check=True).stdout

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--local-format',action='store_true')
    args=ap.parse_args()
    build.mkdir(exist_ok=True)
    src=(root/'R304-L.md').read_text(encoding='utf-8')
    intro,body=src.split('\n## 1　',1)
    abstract=pandoc(intro.split('### 摘要',1)[1])
    body='## 1　'+body
    body=re.sub(r'^##(#+)? ',lambda m:'#'+(m.group(1) or '')+' ',body,flags=re.M)
    tex=pandoc(body)
    assert tex.count(r'\section{')==14 and r'\#' not in tex
    for name in (r'\section{2 ',r'\section{14 ',r'\subsection{14.3'):
        if name not in tex: name=name.replace(' ','　')
        assert name in tex, name
        tex=tex.replace(name,r'\clearpage'+name)
    for trigger,height in [('此时局部最优曲线满足',5),('共享半周旋转下的精确结果四舍五入如下。',14)]:
        assert trigger in tex
        tex=tex.replace(trigger,r'\Needspace{'+str(height)+r'\baselineskip}'+trigger)
    template=(root/'repro/report.tex').read_text(encoding='utf-8')
    out=template.replace('% ABSTRACT',abstract).replace('% BODY',tex)
    (build/'R304-L.tex').write_text(out,encoding='utf-8')
    env=os.environ.copy()
    def run(cmd,log):
        with (build/log).open('w') as fh:
            z=subprocess.run(cmd,cwd=build,env=env,stdout=fh,stderr=subprocess.STDOUT)
        if z.returncode:
            print((build/log).read_text(encoding='utf-8',errors='replace')[-3500:])
            z.check_returncode()
    if args.local_format:
        env.update(TEXMF='{.,/usr/share/texlive/texmf-dist,/usr/share/texmf,/etc/texmf}',
             TEXMFVAR=str(build),TEXMFCONFIG=str(build),TEXMFCACHE=str(build),TEXFORMATS='.:'+str(build))
        if not (build/'xelatex.fmt').exists():
            run(['xetex','-ini','-etex','-progname=xelatex','-jobname=xelatex',
                 '-interaction=nonstopmode','-halt-on-error','xelatex.ini'],'init.txt')
    for n in (1,2,3):
        run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error','R304-L.tex'],
             'latex'+str(n)+'.txt')
    log=(build/'R304-L.log').read_text(encoding='utf-8',errors='replace')
    for line in log.splitlines():
        if 'Overfull' in line or 'Missing character' in line or 'Output written' in line or 'Warning:' in line:
            print(line)
    shutil.copyfile(build/'R304-L.pdf',root/'R304-L.pdf')
if __name__=='__main__':main()
