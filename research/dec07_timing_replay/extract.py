"""Read only complete numeric members in a verified official NPZ tail."""
import hashlib
import io
import pathlib
import re
import sys
import zipfile
import numpy as np

IDENTITY = {
    1: (4034704235, '"f07cb36b-65826b9fbce16"'),
    2: (5073849354, '"12e6ccc0a-65826ea4ba38f"'),
}
LENGTH = 2097152

class ReadTail(io.RawIOBase):
    def __init__(self, size, tail):
        self.size, self.tail, self.pos = size, tail, 0
        self.start = size-len(tail)
    def seek(self, offset, whence=0):
        p = (0, self.pos, self.size)[whence]+offset
        if p < 0:
            raise ValueError("negative offset")
        self.pos = p
        return self.pos
    def tell(self):
        return self.pos
    def read(self, n=-1):
        if self.pos < self.start:
            raise ValueError("requested bytes outside downloaded tail")
        a = self.pos-self.start
        b = self.tail[a:] if n < 0 else self.tail[a:a+n]
        self.pos += len(b)
        return b
    def seekable(self):
        return True
    def readable(self):
        return True

def dataset(folder, week, timing_only=False):
    size, etag = IDENTITY[week]
    base = pathlib.Path(folder)/f'meta-{week}'
    hdr = base.with_suffix('.hdr').read_text().splitlines()
    assert any(re.fullmatch(r'HTTP/\S+ 206\s*', h) for h in hdr)
    assert f'content-range: bytes {size-LENGTH}-{size-1}/{size}' in [h.lower() for h in hdr]
    assert f'etag: {etag}' in [h.lower() for h in hdr]
    tail = base.read_bytes()
    assert len(tail)==LENGTH
    with zipfile.ZipFile(ReadTail(size,tail)) as zip:
        out={}
        for name in (('timestamps','samples_per_bin') if timing_only else ('pos','timestamps','ap_numbers','samples_per_bin','window_len','ap_pos')):
            info=zip.getinfo(name+'.npy')
            assert info.file_size < 6000000 and info.header_offset >= size-LENGTH
            b=zip.read(info)  # zipfile verifies CRC over each entire member
            a=np.load(io.BytesIO(b), allow_pickle=False)
            out[name]=a
        return out,hashlib.sha256(tail).hexdigest()

if __name__=='__main__':
    for w in (1,2):
        a,h=dataset(sys.argv[1],w)
        for k,v in a.items():
            print(w,k,v.shape,v.dtype)
        print(h)
