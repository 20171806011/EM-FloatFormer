"""Retrieve public 5-min BRAMS files through the authors' published PyBRAMS API."""
from concurrent.futures import ThreadPoolExecutor
import csv
from datetime import datetime,timedelta,timezone
import json
from pathlib import Path
import subprocess
from urllib.parse import urlparse

STATIONS = ["BEHUMA", "BEDINA", "BEGENT", "BELIEG", "BELEUV", "BEHASS"]
STATIONS = [s+"_SYS001" for s in STATIONS]
def events():
    with Path(__file__).with_name("events.csv").open() as f:
        return [(r["event"],datetime.fromisoformat(r["utc"])) for r in csv.DictReader(f)]

def fetch_meta(event,t):
    p = Path(f"data/{event}.json")
    if not p.exists():
        cmd = ["curl","-fSs","--retry","1","--max-time","18",
               "https://brams.aeronomie.be/v1/file.php",
               "--data-urlencode",f"from={(t-timedelta(seconds=36)).isoformat(sep=' ')}",
               "--data-urlencode",f"to={(t+timedelta(seconds=36)).isoformat(sep=' ')}"]
        for s in STATIONS:
            cmd += ["--data-urlencode",f"system_code[]={s}"]
        rows = json.loads(subprocess.check_output(cmd))
        assert isinstance(rows,list)
        p.write_text(json.dumps(rows,indent=2)+"\n")
    return json.loads(p.read_text())

def download(item):
    event,row = item
    s=row["system_code"]
    p = Path(f"data/{event}_{s}.wav")
    if not p.exists():
        u=urlparse(row["wav_url"])
        assert (u.scheme,u.netloc,u.path)==("https","brams.aeronomie.be","/downloader.php")
        tmp=p.with_suffix(".part")
        subprocess.run(["curl","-fSs","--retry","1","--max-time","20",
                        "--max-filesize","5000000",row["wav_url"],"-o",str(tmp)],check=True)
        with tmp.open("rb") as f:
            assert f.read(4)==b"RIFF"
        tmp.rename(p)
    return str(p)

def main():
    Path("data").mkdir(exist_ok=True)
    e=events()
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = []
        for (event,t),rows in zip(e,pool.map(lambda et:fetch_meta(*et),e)):
            start,end=(int((t.replace(tzinfo=timezone.utc)+timedelta(seconds=i)).timestamp()*1e6)
                       for i in (-36,36))
            selected=[r for r in rows if r["system_code"] in STATIONS and
                      int(r["precise_start"])<=start and int(r["precise_end"])>=end]
            print(event,[r["system_code"] for r in selected],flush=True)
            assert len({r["system_code"] for r in selected})==len(selected)
            jobs += [(event,r) for r in selected]
        for res in pool.map(download,jobs):
            print(res,flush=True)
if __name__=="__main__":
    main()
