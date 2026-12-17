"""Trusted arithmetic adapter. Takes only fixed length records on stdin."""
import sys
from struct import Struct

def main(mode):
    source = sys.stdin.buffer.read()
    if mode == 'select':
        src,dst = Struct('<iiBi'),Struct('<i')
    elif mode in ('distance-first','threshold-first'):
        src,dst = Struct('<i'),Struct('<iB' if mode=='distance-first' else '<Bi')
    else:
        raise ValueError('unknown stage')
    if len(source)%src.size: raise ValueError('short frame')
    rows = bytearray()
    for row in src.iter_unpack(source):
        if mode == 'select':
            x,xx,j,c = row
            if j not in (0,1): raise ValueError('unknown setting')
            rows.extend(dst.pack((x,xx)[j]+c))
        else:
            z, = row
            ans = z,int(z<6000)
            rows.extend(dst.pack(*ans if mode=='distance-first' else reversed(ans)))
    sys.stdout.buffer.write(rows)

if __name__=='__main__':
    main(sys.argv[1])
