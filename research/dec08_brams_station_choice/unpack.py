"""Rebuild the budget/URL metadata snapshot from its compact public fields."""
from pathlib import Path
import json
def load_metadata():
    p=json.loads(Path('meta-packed.json').read_text())
    out=[]
    for s,h,m,a,b in p['rows']:
        name=f'RAD_BEDOUR_202608{12 if h==23 else 13}_{h:02d}{m:02d}_{s}_SYS001.wav'
        url=f'https://brams.aeronomie.be/downloader.php?type=wav&system={s}_SYS001&year=2026&month=08&day={12 if h==23 else 13}&hours={h:02d}&minutes={m:02d}'
        out.append(dict(location_code=s,precise_start=a,precise_end=b,wav_name=name,wav_url=url))
    return out
if __name__=='__main__':
    raw=json.loads(Path('source-meta.json').read_text())
    replay=load_metadata()
    assert replay==[{k:m[k] for k in replay[0]} for m in raw]
    print(len(replay), "archive metadata rows match")
