"""Read a fixed, compact subset of Balis (2023) Zenodo 7686085. Never unpack a tree."""
from __future__ import annotations
import argparse
import hashlib
import io
import json
from pathlib import Path
import struct
import urllib.request
import zipfile
import zlib

HERE = Path(__file__).resolve().parent
URL = 'https://zenodo.org/api/records/7686085/files/bramstrajectories-main.zip/content'
TOTAL = 1021872542
ROOT = 'bramstrajectories-main/'
WORKBOOK = ROOT + 'XLS/Data_ALL_BeNeLux_2020_07.xlsx'
DEV = (79, 105, 188, 282)
TEST = (477, 532, 536, 598, 709, 773)
IDS = DEV + TEST


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def retrieve(lo, hi):
    req = urllib.request.Request(URL, headers={'Range': f'bytes={lo}-{hi}',
                                               'Accept-Encoding': 'identity'})
    with urllib.request.urlopen(req, timeout=120) as r:
        require(r.status == 206 and r.headers.get('Content-Range') ==
                f'bytes {lo}-{hi}/{TOTAL}', 'Range unsupported: use local full ZIP instead')
        payload = r.read(hi - lo + 2)
        require(len(payload) == hi - lo + 1, 'short or overlong range response')
    return payload


def member(data, info):
    """Exact one-member slice, no descriptor and no path extraction."""
    require(data[:4] == b'PK\x03\x04', info.filename)
    fn, extra = struct.unpack_from('<HH', data, 26)
    start = 30 + fn + extra
    require(data[30:30+fn].decode('ascii') == info.filename, 'filename mismatch')
    require(info.compress_type == zipfile.ZIP_DEFLATED and
            len(data) == start + info.compress_size, 'unexpected local member format')
    payload = zlib.decompress(data[start:], -15)
    require(len(payload) == info.file_size and zlib.crc32(payload) == info.CRC,
            'uncompressed length or CRC mismatch')
    return payload


class Archive:
    def __init__(self, cache: Path, remote=False, full=None):
        self.lock = json.loads((HERE/'inputs.lock.json').read_text())
        self.cache, self.remote, self.full = cache, remote, full
        if full is not None:
            require(full.stat().st_size == TOTAL, 'ZIP length')
            with full.open('rb') as fh:
                digest = hashlib.file_digest(fh, 'md5').hexdigest()
            require(digest == self.lock['zenodo_md5'], 'full archive checksum')
        self.tail = self.read('z2tail')
        self.z = zipfile.ZipFile(io.BytesIO(self.tail))
        self.infos = self.z.infolist()
        self.wavs = [x for x in self.infos if x.filename.endswith('.wav')]
        self.ids = {int(x.filename.split('/')[2][10:]) for x in self.wavs}
        require(len(self.infos) == 730 and len(self.wavs) == 349 and
                self.ids == set(IDS) and self.z.comment.decode('ascii') ==
                self.lock['zip_comment'], 'source inventory drift')
        self.witness = {}
        for name, spec in self.lock['members'].items():
            if name.startswith(ROOT+'TrajectoryComputation/'):
                raw = self.local(name, 'code')
                self.witness[name] = sha(raw)

    def read(self, key):
        spec = self.lock['ranges'][key]
        lo, hi = spec['first'], spec['last']
        path = self.cache/key
        if path.is_file():
            b = path.read_bytes()
        elif self.remote or self.full:
            if self.full:
                with self.full.open('rb') as fh:
                    fh.seek(lo)
                    b = fh.read(hi - lo + 1)
            else:
                b = retrieve(lo, hi)
            require(sha(b) == spec['sha256'], f'{key}: range hash')
            self.cache.mkdir(exist_ok=True, parents=True)
            path.write_bytes(b)
        else:
            raise FileNotFoundError(f'Missing {key}; run archive.py CACHE --fetch')
        require(len(b) == hi - lo + 1 and sha(b) == spec['sha256'],
                f'{key}: cached length or hash')
        return b

    def local(self, name, key):
        info = self.z.getinfo(name)
        spec = self.lock['members'][name]
        require(spec['range'] == key, f'{name} source region')
        base = TOTAL - len(self.tail) - self.lock['ranges'][key]['first']
        at = self.infos.index(info)
        lo = info.header_offset + base
        hi = self.infos[at+1].header_offset + base
        raw = member(self.read(key)[lo:hi], info)
        require(sha(raw) == spec['sha256'], f'{name} hash')
        return raw

    def waveform(self, event):
        folder = ROOT + f'WAV/Trajectory{event}/'
        matches = [x.filename for x in self.wavs if x.filename.startswith(folder)
                   and x.filename.endswith('_BEHUMA_SYS001.wav')]
        require(len(matches) == 1, f'nonunique match for {event}')
        name = matches[0]
        return name, self.local(name, f'Trajectory{event}.part')

    def workbook(self):
        raw = self.z.read(WORKBOOK)
        require(sha(raw) == self.lock['members'][WORKBOOK]['sha256'], 'optical table hash')
        return raw


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache', type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--fetch', action='store_true')
    source.add_argument('--zip', type=Path)
    args = parser.parse_args()
    archive = Archive(args.cache, remote=args.fetch, full=args.zip)
    for tid in IDS:
        fname, data = archive.waveform(tid)
        print(sha(data), fname, flush=True)
    print(sha(archive.workbook()), WORKBOOK)
