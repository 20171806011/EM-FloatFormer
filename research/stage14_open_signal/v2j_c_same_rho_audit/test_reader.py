"""Public stdlib input ABI check: invented arithmetic, NOT G2 or real pilot data."""
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import content_decoder as d

STARTS=(913,4738)

def seq(tag):
    return tuple(1 if sha256(tag+str(x).encode()).digest()[0]&1 else -1 for x in range(128))

def row(k,q,sign=1):
    values=[sign*q[(i+k)%128]/16 for i in range(128)]+[.75]
    return b"".join(struct.pack("<f",v)[2:] for v in values)+bytes(d.ROW_B-2*len(values))

def bank(q):
    return b"".join(row(k,q,sign) for sign in (1,-1) for k in range(128))

def sample_frame(pilots):
    a=[bytes(d.ROW_B)]*116
    for q,start in zip(pilots,STARTS,strict=True):
        off=128-start%128
        for i in range(start//128,(start+768)//128+1):
            a[i]=row(off,q)
    return b"".join(a)

class Public(unittest.TestCase):
    def test_handshake_both_orders(self):
        q=(seq(b"public ABI x"),seq(b"public ABI y"))
        fr=sample_frame(q)
        a,b=map(bank,q)
        self.assertEqual(len(fr),593920)
        self.assertEqual(len(a),1310720)
        def run(xs):
            vals=[]
            with subprocess.Popen([sys.executable,"-I","-B","-S",str(HERE/"content_decoder.py")],
                    stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
                p.stdin.write(fr);p.stdin.flush()
                self.assertEqual(p.stdout.readline(),b"READY\n")
                for x in xs:
                    p.stdin.write(x);p.stdin.flush()
                    vals.append(json.loads(p.stdout.readline()))
                p.stdin.close()
                self.assertEqual(p.wait(timeout=8),0)
                self.assertEqual(p.stderr.read(),b"")
                p.stdout.close();p.stderr.close()
            return vals
        x=run([a,a,b]); y=run([b,a,a])
        self.assertEqual(x,y[::-1])
        self.assertEqual(x[0],x[1])
        self.assertEqual([x[0]["sample"],x[2]["sample"]],[[n,n+769] for n in STARTS])

    def test_abstention_and_malformed(self):
        q=seq(b"public ABI geometry")
        p,w=d.decode_scene(bytes(593920))
        self.assertEqual(d.decode_ref(bank(q),p,w)["status"],"UNKNOWN")
        with self.assertRaises(d.Reject):d.decode_ref(bank(q)[:-1],p,w)
        with self.assertRaises(d.Reject):d.decode_scene(bytes([128,127])+bytes(593918))

if __name__=="__main__":
    unittest.main(verbosity=2)
