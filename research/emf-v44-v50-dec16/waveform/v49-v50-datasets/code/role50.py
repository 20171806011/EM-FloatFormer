"""Fresh development generation, route check and novelty helpers for V50.
No pretrained/fitted weights or prior custodian data enter this module.
"""
from contextlib import contextmanager
import numpy as np
import factory49 as d
DOMAIN='EMF/V50/anchored-slot-development/20261216/v1'
@contextmanager
def own_namespace():
    old=d.NS;d.NS=DOMAIN
    try:yield
    finally:d.NS=old
def measured_block_gap_samples(x,w):
    if x.shape!=(2,3,12,83) or w.shape!=(2,3):raise ValueError('observed schema')
    early=x[0,w[0]>0,:,-3]
    late=x[1,w[1]>0,:,-3]
    if not early.size or not late.size:raise ValueError('unobservable event')
    gap=float(late.min())-float(early.max())
    if gap<=0:raise ValueError('ambiguous chronology: report failure, never reselect')
    return gap*8192
def one_dev_declaration(key,condition,ordinal,v46_source):
    """Returns anonymous features and separate private records for one's own declaration.
    The caller must separately protect labels and must not supply any held key.
    """
    with own_namespace():
        modules=d.files(v46_source)
        root=d.seed_for(key,'dev',condition,ordinal)
        raw,fp=d.capture(root,condition,'dev',ordinal,modules)
        arrays,_=d.features(raw,modules)
        chronology=[measured_block_gap_samples(x,w) for x,w in zip(arrays['main_x'],arrays['main_w'],strict=True)]
    return arrays,dict(answers=raw[2],fingerprints=fp,observed_gap_samples=chronology)
