"""Single public-session CSI-only encoder. No timestamps, labels, identifiers or prompts."""
from dataclasses import dataclass
import json
import numpy as np

U=299792458.
BANDS=8
WIDTH=1024//BANDS
ANGLES=np.repeat(np.arange(-89,90),175)
CM=np.tile(np.arange(30,901,5),179)


def geometry(spec):
    arr=spec['antennas'][0]
    rc=np.zeros((32,3))
    for r,row in enumerate(arr['assignments']):
        for c,m in enumerate(row):
            rc[m]=[0,(3.5-c)*arr['spacingX'],(1.5-r)*arr['spacingY']]
    rc+=arr['location']
    xyz=np.column_stack((-CM*np.cos(np.deg2rad(ANGLES))/100,
                         -CM*np.sin(np.deg2rad(ANGLES))/100,
                         np.zeros(len(ANGLES))))
    dist=np.linalg.norm(xyz[:,None,:]-rc[None,:,:],axis=2)
    return dist-dist[:,:1]


def band_freq(spec,b):
    return spec['frequency'] + spec['bandwidth']*((b+0.5)*WIDTH-0.5-512)/1024


def calibration(offset):
    cpo=np.asarray(offset['cpo'])[:,None]
    sto=np.asarray(offset['sto'])[:,None]
    if cpo.shape!=sto.shape or cpo.shape!=(32,1):
        raise ValueError('calibration shape')
    return np.exp(1j*(cpo+2*np.pi*sto*np.arange(1024)/1024))


@dataclass(frozen=True)
class Sealed:
    normal: tuple
    no_offset: tuple
    scalar_power: tuple


def encode(z,spec,offset):
    """Both arms separately run the same estimator. No cross-sample fitting.
    Each candidate direction uses x=-r cos(a), y=-r sin(a), z=0.
    """
    n=len(z)
    if z.shape!=(n,32,1024) or not np.isfinite(z).all():
        raise ValueError('CSI shape')
    h=np.concatenate([z*calibration(offset),z])
    d=geometry(spec)
    power=np.zeros((len(h),len(d)))
    for b in range(BANDS):
        x=h[:,:,b*WIDTH:(b+1)*WIDTH]
        cov=(x@x.conj().transpose(0,2,1)).reshape(len(h),-1)
        freq=band_freq(spec,b)
        for i in range(0,len(d),512):
            s=np.exp(-2j*np.pi*freq/U*d[i:i+512])
            # |s^H x|^2 = sum_{ij} conj(s_i) s_j (xx^H)_{ij}.
            weight=(s.conj()[:,:,None]*s[:,None,:]).reshape(len(s),-1)
            power[:,i:i+len(s)]+=(cov@weight.T).real
    if not np.isfinite(power).all() or np.min(np.max(power,axis=1))<=0:
        raise ValueError('nonpositive or nonfinite match')
    best=np.argmax(power,axis=1)
    cells=tuple((int(ANGLES[i]),int(CM[i])) for i in best)
    scalar=tuple(np.mean(np.abs(z)**2,axis=(1,2)).tolist())
    return Sealed(cells[:n],cells[n:],scalar)


def answer(cells,requests):
    """Query indices, not absolute times. Lowest slot breaks top ties."""
    out=[]
    for op,slot in requests:
        if op=='bearing':
            out.append(cells[slot[0]][0])
        elif op=='distance':
            x,y=(cells[j][1] for j in slot)
            out.append(0 if x<y else (1 if y<x else -1))
        elif op=='lateral':
            v=[r*abs(np.sin(np.deg2rad(a)))/100 for a,r in (cells[j] for j in slot)]
            out.append(int(np.argmax(v)))
        else:
            raise ValueError('query')
    return tuple(out)


def selftest(spec,offset):
    """Synthetic noiseless sign/index check; not a measured signal."""
    chosen = [(-37,110),(28,365),(0,195)]
    grid=geometry(spec)
    raw=[]
    for a,r in chosen:
        i=np.flatnonzero((ANGLES==a)&(CM==r)).item()
        signal=np.empty((32,1024),complex)
        for b in range(BANDS):
            w=np.exp(-2j*np.pi*band_freq(spec,b)*grid[i]/U)
            signal[:,b*WIDTH:(b+1)*WIDTH]=w[:,None]
        raw.append(signal/calibration(offset))
    if encode(np.asarray(raw),spec,offset).normal!=tuple(chosen):
        raise ValueError('forward/adjoint test failed')
