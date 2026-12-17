"""Two public RX/TX instrument traces. Python 3.10+, standard library only."""
import argparse,bisect,collections,hashlib,json,pathlib,statistics,struct,urllib.request,zlib
from decimal import Decimal
from fractions import Fraction
U='https://zenodo.org/records/3553653/files/2019-07_raw_dpp-cc430.zip'
SIZE=179323350
SLICES={
 'central':(179257814,179323349,'cdfb99b23f64e986f7bacd678ff918eed396bf950ae241a99b307db0df113d62'),
 'trial71295.bin':(132042383,132655201,'1fd17d50d4e63b90b0e713883880b37c81d4e3f9944fe6dd3dc6f64952b4b692'),
 'trial71294.bin':(132655202,133229781,'895148b8901f81f0af628122c37910748582112b64a2661f005606dec300479a')}
def load(path,name,fetch):
 lo,hi,h=SLICES[name];p=path/name
 if not p.exists() and fetch:
  req=urllib.request.Request(U+'?download=1&window='+name,headers={'Range':f'bytes={lo}-{hi}','Accept-Encoding':'identity'})
  with urllib.request.urlopen(req,timeout=50) as r:
   assert r.status==206 and r.headers['Content-Range']==f'bytes {lo}-{hi}/{SIZE}'
   x=r.read(hi-lo+2)
  assert len(x)==hi-lo+1 and hashlib.sha256(x).hexdigest()==h
  path.mkdir(parents=True,exist_ok=True);p.write_bytes(x)
 b=p.read_bytes();assert len(b)==hi-lo+1 and hashlib.sha256(b).hexdigest()==h
 return b
def members(path,n,fetch):
 tag=f'trial{n}.bin';b=load(path,tag,fetch);z=load(path,'central',fetch)
 i=z.index(b'PK\x01\x02');ret={}
 while z[i:i+4]==b'PK\x01\x02':
  t=struct.unpack_from('<4s6H3I5H2I',z,i);name=z[i+46:i+46+t[10]].decode();i+=46+sum(t[10:13]);base=name.split('/')[-1]
  if f'/{n}/' not in name or base not in ('gpiotracing.csv','serial.csv'):continue
  off=t[-1]-SLICES[tag][0];h=struct.unpack_from('<4s5H3I2H',b,off); assert h[0]==b'PK\x03\x04' and h[3]==8
  assert b[off+30:off+30+h[-2]].decode()==name
  off+=30+sum(h[-2:]);d=zlib.decompress(b[off:off+t[8]],-15)
  assert len(d)==t[9] and zlib.crc32(d)==t[7] and base not in ret;ret[base]=d
 assert len(ret)==2;return ret
def tick(s):
 x=Decimal(s)*10000000;assert int(x)==x;return int(x)
def window(a,lo,hi):return a[bisect.bisect_left(a,lo):bisect.bisect_left(a,hi)]
def near(a,t):
 j=bisect.bisect_left(a,t)
 return min(range(max(0,j-1),min(len(a),j+1)),key=lambda k:(abs(t-a[k]),k))
def audit(files):
 gpio=collections.defaultdict(lambda:collections.defaultdict(list)); rows=collections.defaultdict(list)
 for line in files['gpiotracing.csv'].decode().splitlines()[1:]:
  t,o,n,p,v=line.split(',');assert o==n;gpio[int(n)][p,int(v)].append(tick(t))
 for line in files['serial.csv'].decode().splitlines()[1:]:
  t,o,n,way,txt=line.split(',',4)
  if not txt.startswith('Log:'):continue
  assert way=='r' and o==n
  _,sid,*msg=txt.split(':');rows[int(n)].append((int(sid),msg,tick(t)))
 order,=set(tuple(k for k,m,t in rr) for rr in rows.values());assert set(order)==set(rows) and len(order)==len(set(order))
 for k,rr in rows.items():assert [i for i,m,t in rr if m==['Strobing']]==[k]
 # Choose the lowest-ID observer yielding the expected run of long data slots by GPIO alone.
 # Onset/end must alternate with no overlap, duration between 40 and 120 ms.
 candidates={}
 for n,pins in gpio.items():
  rises=pins['LED1',1];falls=pins['LED1',0];assert rises==sorted(rises) and falls==sorted(falls)
  intervals=[]
  for a in rises:
   j=bisect.bisect_right(falls,a)
   if j<len(falls) and 400000<=falls[j]-a<=1200000:intervals.append((a,falls[j]))
  if len(intervals)==len(order) and all(900000<=y[0]-x[0]<=1200000 for x,y in zip(intervals,intervals[1:])):candidates[n]=[a for a,b in intervals]
 anchor=min(candidates); starts=candidates[anchor]; stops=starts[1:]+[starts[-1]+1070000]
 # Guards only define which node's known slot; timestamps are NOT used to order decoded bits.
 bounds=[(a-20000,b-20000) for a,b in zip(starts,stops)]
 aggregate=collections.Counter();diffs=collections.defaultdict(list);ex=None;excluded=[]
 serialtimes=collections.defaultdict(list);selftails=[]
 for j,src in enumerate(order):
  lo,hi=bounds[j];sg=gpio[src];on=window(sg['INT1',1],lo,hi);off=window(sg['INT1',0],lo,hi)
  if len(on)!=100 or len(off)!=100 or not all(a<b for a,b in zip(on,off)) or any(b>=a for b,a in zip(off,on[1:])):
   excluded.append([src,'source traces',len(on),len(off)]);continue
  selftails.append(rows[src][j][2]-off[-1])
  for r,rr in rows.items():
   if r==src:continue
   s,m,stamp=rr[j];assert s==src
   if len(m)!=2:excluded.append([src,r,'no bitmap']);continue
   bits=''.join(f'{int(q):08b}' for q in m[1].split('.') if q)
   if len(bits)!=104 or bits[100:]!='0000':excluded.append([src,r,'invalid trailing bits',bits[100:]]);continue
   ids=[i for i,b in enumerate(bits[:100]) if b=='1'];rx=window(gpio[r]['INT1',1],lo,hi)
   if len(ids)!=len(rx) or len(ids)!=int(m[0]):excluded.append([src,r,'count mismatch',len(ids),len(rx),int(m[0])]);continue
   aggregate['pairs']+=1;aggregate['pairs_with_success']+=bool(rx);aggregate['positions']+=100;aggregate['markers']+=len(rx)
   serialtimes[r,stamp].append((src,len(rx)));same_end=same_on=same_serial=True
   for edge,arr in [('tx_rise',on),('tx_fall',off)]:
    predicted=[near(arr,x) for x in rx];matched=len(set(ids)&set(predicted));aggregate[edge+'_unordered_id_overlap']+=matched
    aggregate[edge+'_repeated_candidate_count']+=len(predicted)-len(set(predicted))
   for idx,x in zip(ids,rx):
    pos1,pos2=near(on,x),near(off,x);idxs=near(off,stamp)
    for key,k in [('tx_rise',pos1),('tx_fall',pos2),('serial_stamp_given_correct_source_slot',idxs)]:
     aggregate[key+'_correct']+=k==idx
    aggregate['tx_rise_off_by_plus_one']+=pos1==idx+1
    same_end &= pos2==idx;same_on &= pos1==idx;same_serial &= idxs==idx
    diffs['rx_minus_tx_fall_ticks'].append(x-off[idx]);diffs['rx_minus_tx_rise_ticks'].append(x-on[idx])
    diffs['tx_high_duration_ticks'].append(off[idx]-on[idx])
    if idx<99:diffs['next_tx_on_minus_this_tx_on_ticks'].append(on[idx+1]-on[idx])
    if ex is None and pos1!=idx and pos2==idx:ex={'source':src,'receiver':r,'decoded_index':idx,'nearest_rise_index':pos1,'nearest_fall_index':pos2,'rx_minus_decoded_tx_on_ticks':x-on[idx],'rx_minus_decoded_tx_off_ticks':x-off[idx]}
   if rx:
    for key,v in [('tx_rise',same_on),('tx_fall',same_end),('serial_stamp_given_correct_source_slot',same_serial)]:aggregate[key+'_whole_positive_pair_exact']+=v
 positives=[[(s,n) for s,n in v if n>0] for v in serialtimes.values()]
 stats={k:[min(v),statistics.median(v),max(v)] for k,v in sorted(diffs.items())}
 return dict(member_sha256={k:hashlib.sha256(v).hexdigest() for k,v in sorted(files.items())},n_sources=len(order),possible_directed_links=len(order)*(len(order)-1),anchor=anchor,n_anchor_candidates=len(candidates),counts=dict(sorted(aggregate.items())),excluded=excluded,example=ex,intervals_min_median_max_100ns=stats,source_serial_minus_own_last_tx_fall_minmax_100ns=[min(selftails),max(selftails)],serial_groups_with_multiple_positive_sources=sum(len(v)>1 for v in positives),largest_positive_source_collision=max(map(len,positives)),largest_event_count_identical_receiver_and_serial_time=max(sum(n for s,n in v) for v in positives))
def main():
 p=argparse.ArgumentParser();p.add_argument('cache',type=pathlib.Path);p.add_argument('--fetch',action='store_true');a=p.parse_args()
 print(json.dumps({str(n):audit(members(a.cache,n,a.fetch)) for n in (71295,71294)},indent=2,sort_keys=True))
if __name__=='__main__':main()
