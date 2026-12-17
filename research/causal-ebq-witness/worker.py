"""A fixed, trusted toy worker. Only the framing shim sees the nonce."""
from hashlib import sha256
from math import gcd
import sys


def compute(payload):
    x, y, z = (c-128 for c in payload[:3])
    if len(payload)==3:
        d = gcd(x,y,z) or 1
        return bytes(v//d + 128 for v in (x,y,z))
    if len(payload)!=4 or payload[3]>2:
        raise ValueError
    # Compute only the selected observable; there is no trainable component.
    if payload[3]==0:
        v = x+y
    elif payload[3]==1:
        v = y-z
    else:
        v = x-y+z
    return b'ABSTAIN' if v==0 else (b'1' if v>0 else b'0')


def main():
    frame = sys.stdin.buffer.read()
    if len(frame) not in (19,20):
        raise ValueError
    out = compute(frame[16:])
    receipt = sha256(b'W1' + bytes([len(frame)]) + frame + out).digest()
    sys.stdout.buffer.write(receipt + out)


if __name__=='__main__':
    main()
