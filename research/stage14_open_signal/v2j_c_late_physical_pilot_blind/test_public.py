"""Pure stdlib synthetic frame and query-controls. No live source/custody."""
import base64
import json
from pathlib import Path
import struct
import subprocess
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import public_decoder as d


def row(*vals):
    return b"".join(struct.pack("<f",x)[2:] for x in vals) + bytes(d.ROW_B-2*len(vals))


def frame():
    empty=bytes(d.ROW_B)
    rows=[empty]*116
    for j in range(3,10):
        rows[j]=row(1.0,j/256)
    for j in range(38,45):
        rows[j]=row(.75,(-1)**j*.625)
    return b"".join(rows)


def ref(mode,factor=False):
    def entry(i):
        x=1 if mode==0 else (-1)**(i//128)
        return struct.pack("<ff",*[(x,0),(0,2*x)][factor])
    z=b"".join(entry(i) for i in range(d.REF_N))
    return dict(ref=base64.b64encode(z).decode())


class Fixed(unittest.TestCase):
    def test_public_geometry(self):
        s,w=d.scene(frame())
        a,aa,b=[d.answer(s,w,r) for r in (ref(0),ref(0,True),ref(1))]
        self.assertEqual(a,aa)
        self.assertEqual(a["grid"],[384,1280])
        self.assertEqual(a["sample"],[448,1216])
        self.assertEqual(b["grid"],[4864,5760])
        self.assertEqual(b["sample"],[4928,5696])

    def test_late_frames_handshake(self):
        argv=[sys.executable,"-I","-B","-S",str(HERE/"public_decoder.py")]
        def order(refs):
            with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
                p.stdin.write(frame()); p.stdin.flush()
                self.assertEqual(p.stdout.readline(),b"READY\n")
                got=[]
                for x in refs:
                    p.stdin.write((json.dumps(x)+"\n").encode());p.stdin.flush()
                    got.append(json.loads(p.stdout.readline()))
                p.stdin.close();self.assertEqual(p.wait(timeout=5),0)
                self.assertEqual(p.stderr.read(),b"")
                return got
        a=order((ref(0),ref(0,True),ref(1)))
        b=order((ref(1),ref(0,True),ref(0)))
        self.assertEqual(a,list(reversed(b)))

    def test_ambiguity_and_malformed(self):
        s,w=d.scene(bytes(d.PACKET_B))
        self.assertEqual(d.answer(s,w,ref(0)),{"status":"UNKNOWN","reason":"NOT_TWO_SEPARATED_LONG_RUNS"})
        with self.assertRaises(d.Reject): d.scene(frame()[:-1])
        with self.assertRaises(d.Reject): d.scene(b"\x80\x7f"+frame()[2:])
        s,w=d.scene(frame())
        zero=dict(ref=base64.b64encode(bytes(d.REF_B)).decode())
        self.assertEqual(d.answer(s,w,zero)["reason"],"REF_INSUFFICIENT_LAG_COHERENCE")
        with self.assertRaises(d.Reject): d.answer(s,w,ref(0)|{"label":"fake"})
        with self.assertRaises(d.Reject): d.strict(b'{"ref":"a","ref":"b"}')


if __name__=="__main__":
    unittest.main(verbosity=2)
