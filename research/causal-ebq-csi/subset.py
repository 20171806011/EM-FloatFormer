"""Optional retrieval of an exact, small public CC BY 4.0 subset, never the full archive."""
import concurrent.futures
from hashlib import sha256
import json
from pathlib import Path
import sys
import urllib.request

SIZE = 3448949067
L = 262657
SEED_ROWS = [64+128*j for j in range(8)]
TEST_ROWS = [1024+(2*j+1)*(13131-1024)//64 for j in range(32)]
ROWS = SEED_ROWS + TEST_ROWS
URL = 'https://darus.uni-stuttgart.de/api/access/datafile/68409'
URLS = {'offset.json': 'https://dichasus.github.io/datasets/data/dichasus-015x/reftx-offsets-dichasus-015x.json',
        'spec.json': 'https://darus.uni-stuttgart.de/api/access/datafile/68403'}
META = {'spec.json':'98f3573cff1050b36e3b7c5fa0b2878501e2bc4840df60d05787a95986ae0a46',
        'offset.json':'2544dcd5a3a04b4e492e57e93c808e01bb71dc00374415ca7fb0b6978be930bf'}


def fail(why):
    raise ValueError(why)


def filename(i):
    return 'frame%05d.bin'%i


def get(i):
    a = i*L
    span = f'{a}-{a+L-1}'
    req = urllib.request.Request(URL,headers={'Range':'bytes='+span,'Accept-Encoding':'identity'})
    with urllib.request.urlopen(req,timeout=55) as response:
        if response.status!=206 or response.headers.get('Content-Range') != 'bytes '+span+'/'+str(SIZE):
            fail('wrong or unsupported HTTP Range')
        data=response.read(L+1)
    if len(data)!=L or int.from_bytes(data[:8],'little')+16!=L:
        fail('bad record boundary')
    return data


def collect(root,expected):
    root.mkdir(exist_ok=True)
    for name,u in URLS.items():
        dest=root/name
        if not dest.exists():
            with urllib.request.urlopen(u,timeout=50) as r:
                data=r.read(16384)
            if sha256(data).hexdigest()!=META[name]:
                fail('changed public metadata')
            dest.write_bytes(data)
        if sha256(dest.read_bytes()).hexdigest()!=META[name]:
            fail('changed local metadata')

    def one(i):
        dest=root/filename(i)
        try:
            if not dest.exists():
                data=get(i)
                if expected and sha256(data).hexdigest()!=expected[dest.name]:
                    fail('changed public range')
                dest.write_bytes(data)
            if expected and sha256(dest.read_bytes()).hexdigest()!=expected[dest.name]:
                fail('changed local range')
            print(i,'OK',flush=True)
            return True
        except (OSError, ValueError) as e:
            print(i,type(e).__name__,getattr(e,'code',''),flush=True)
            return False
    if not one(ROWS[0]):
        fail('first range failed')
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        good=list(pool.map(one,ROWS[1:]))
    if not all(good):
        fail('incomplete subset; no substitution')


if __name__=='__main__':
    lock=Path(__file__).with_name('pinned.json')
    collect(Path(sys.argv[1]),json.loads(lock.read_text()))
