"""Download the listed official power logs. No private access is needed."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

PIN="5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a"
BASE=f"https://raw.githubusercontent.com/mlcommons/inference_results_v5.1/{PIN}/"
def paths():
    return Path(__file__).with_name("paths.txt").read_text().splitlines()
def fetch(row):
    i,p = row
    src=p.rsplit("/",1)[0]
    for name in ("spl.txt","mlperf_log_detail.txt"):
        target=Path(f"data/{i}_{name}")
        if not target.exists():
            tmp=target.with_suffix(".part")
            subprocess.run(["curl","-fsSL","--retry","2","--max-time","30",
                            BASE+src+"/"+name,"-o",str(tmp)],check=True)
            tmp.rename(target)
    return i
if __name__=="__main__":
    Path("data").mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        print(list(pool.map(fetch,enumerate(paths()))))
