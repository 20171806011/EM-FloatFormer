"""Holdout custody gets label-free bank only after the declared final checkpoint."""
import json,shutil,tarfile
from pathlib import Path
from colab_owner_stop42 import sha

def materialize_label_free(root,owner,final,expected_sha,guard):
    root=Path(root).resolve();owner=Path(owner).resolve()
    assert final['optimizer_steps']==345 and isinstance(final['qwen_sha'],str) and len(final['qwen_sha'])==64
    dest=root/'held-bank'; manifest=dest/'bank.json'
    assert dest.exists() and sha(manifest)==expected_sha
    target={'features.bin','input.jsonl','public.jsonl','fingerprints.json'}
    assert {p.name for p in dest.iterdir()}=={'bank.json'}
    m=json.loads((root/'BANK-UPLOADS.json').read_text())['held']
    dd=root/'held-archive.local'
    try:
        with dd.open('xb') as out:
            for c in m['parts']:
                guard()
                v=owner/c['name']
                assert sha(v)==c['sha256']
                with v.open('rb') as f:shutil.copyfileobj(f,out,1<<20)
        assert sha(dd)==m['sha256']
        with tarfile.open(dd,mode='r:gz') as tf:
            entries=tf.getmembers()
            assert len(entries)==len(m['files']) and {x.name for x in entries}==set(m['files'])
            for e in entries:
                if e.name not in target:continue
                guard()
                assert e.isfile()
                with tf.extractfile(e) as f,(dest/e.name).open('xb') as out:shutil.copyfileobj(f,out,1<<20)
                assert sha(dest/e.name)==m['files'][e.name]
        assert {q.name for q in dest.iterdir()}==target|{'bank.json'}
    finally:
        if dd.exists():dd.unlink()
