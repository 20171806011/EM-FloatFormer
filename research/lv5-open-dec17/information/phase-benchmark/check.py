"""Pure finite diagnostic. Lower bound by common-observation clique,
upper by fully testing the proposed archive. No learner, waveform data or model."""
from itertools import product
from collections import Counter,defaultdict
import argparse,json
from pathlib import Path
def parity(v,h):return (v&h).bit_count()%2
def linear(rows,v):return tuple(parity(v,r) for r in rows)
def pcm(b):return ((1 if not b else -1),1)
def read(z):return int(z[0]<0)
def obs(H,G,x,e):return tuple(pcm(parity(x,h)^parity(e,g)) for h,g in zip(H,G))
def projected(y,amp):return tuple(tuple(map(abs,s)) for s in y) if amp else y
def cert(worlds,Ts,archive,rows,amp=False):
    """Independent exact semantics: metered menu(s) and task index revealed at decode."""
    table={};big=0; collisions=[];witness=None
    for name,G in worlds:
      fib=defaultdict(dict)
      for x,e in rows:
        yy=projected(obs(H,G,x,e),amp)
        need=linear(Ts,x)
        fib[yy].setdefault(need,x)
        key=name,linear(archive,x),yy
        if key in table and table[key][0]!=need:
          collisions.append([name,table[key][1],x,e])
        else:table[key]=(need,x)
      for yy,data in fib.items():
        if len(data)>big:
          big=len(data);witness=[name,yy,list(data.values())]
    lower=(big-1).bit_length()
    return dict(lower=lower,upper=(len(archive) if not collisions else None),
                clique_size=big,witness=witness,archive_rows=archive,
                rejected_example=collisions[0] if collisions else None)

def decoder(name,task,a,y):
    p,q,r,s,pilot=map(read,y)
    if name=='paired':
      u,v=a
      return (p^q,u) if task==0 else (r^s,v)
    b,u,v=a
    return (p^pilot^b,u) if task==0 else (r^pilot^s^q^b,v)

def main():
    global H
    p=argparse.ArgumentParser()
    p.add_argument('fixture',nargs='?',default=str(Path(__file__).with_name('fixture.json')))
    F=json.loads(Path(p.parse_args().fixture).read_text())
    H=F['signal_rows'];G=F['noise_menus'];T=F['tasks'];allT=sum(T,[])
    menus=list(G.items())
    rows=list(product(range(1<<F['payload_bits']),range(1<<F['noise_bits'])))
    marginals=0
    for x in range(1<<F['payload_bits']):
      Ms=[]
      for name,g in menus:
        bycol=list(zip(*(obs(H,g,x,e) for e in range(1<<F['noise_bits']))))
        Ms.append([Counter(c) for c in bycol])
      assert all(m==Ms[0] for m in Ms) and all(len(c)==2 for c in Ms[0])
      marginals+=len(H)
    O={'local_signed_marginals':marginals,'menus':{},
       'scope':'integer finite phase symbols only; signed waveform construction not noise measurement'}
    for name,g in menus:
      pairs=[(name,g)]
      j=cert(pairs,allT,F['late_task_archives'][name],rows)
      s=[cert(pairs,t,a,rows) for t,a in zip(T,F['early_task_archives'][name])]
      av=cert(pairs,allT,F['amp_archive'],rows,amp=True)
      assert all(c['lower']==c['upper'] for c in [j,*s,av])
      assert av['lower']==4
      O['menus'][name]=dict(early_task=s,late_task=j,late_abs_IQ_only=av)
      for (x,e),task in product(rows,range(2)):
        a=linear(F['late_task_archives'][name],x)
        assert decoder(name,task,a,obs(H,g,x,e))==linear(T[task],x)
    wrong=0
    for x,task in product(range(1<<F['payload_bits']),range(2)):
      a=linear(F['late_task_archives']['paired'],x)
      errs=sum(decoder('paired',task,a,obs(H,G['crossed'],x,e))!=linear(T[task],x) for e in range(4))
      assert errs==2
      wrong+=errs
    O['wrong_correlation_test']=dict(errors=wrong,trials=len(rows)*2)
    O['late_menu_and_late_task']=cert(menus,allT,F['late_task_archives']['crossed'],rows)
    O['bad_abs_control']=cert(menus,allT,F['late_task_archives']['crossed'],rows,amp=True)
    assert O['late_menu_and_late_task']['lower']==O['late_menu_and_late_task']['upper']==3
    assert O['bad_abs_control']['upper'] is None
    assert [O['menus'][n]['late_task']['lower'] for n in ['paired','crossed']]==[2,3]
    print(json.dumps(O,sort_keys=True,indent=2))
if __name__=='__main__':main()
