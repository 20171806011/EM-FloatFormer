import copy
import json
import re
from collections import defaultdict

TARGET='https://zenodo.org/records/20341802/files/sigmfs.zip'
ROSTER={'RRH1','RRH2','RRH3','RRH4'}
def transport(r):
    if not r['hard_cap']:return 'NO_TRANSPORT_WIRE_CAP'
    if r['uri']!=TARGET or r['redirect']:return 'ABORT_ROUTE_DRIFT'
    if r['status']!=206:return 'ABORT_NON_206'
    if r['headers_bytes']>8192:return 'ABORT_HEADERS_BUDGET'
    if r['encoding']!='identity':return 'ABORT_ENCODING'
    m=re.fullmatch(r'bytes ([0-9]{1,19})-([0-9]{1,19})/([0-9]{1,19})',r['range'])
    if not m:return 'ABORT_CONTENT_RANGE'
    lo,hi,total=map(int,m.groups())
    if total<=22 or (lo,hi)!=(total-22,total-1) or r['len']!=22:return 'ABORT_SUFFIX_OR_LENGTH'
    return 'DRY_HTTP_SHAPE_ONLY'

def manifest(rows,files):
    groups=defaultdict(set)
    sessions=defaultdict(set)
    byevent={}
    for session,tx,rrh,path,start,count,fold in rows:
        if not isinstance(start,int) or not isinstance(count,int):return 'FAIL_UNVALIDATED_SAMPLE_UNITS'
        if (session,tx) in byevent and byevent[session,tx]!=fold:return 'FAIL_SPLIT_GROUP'
        byevent[session,tx]=fold
        sessions[session].add(fold)
        if len(sessions[session])>1:return 'FAIL_SPLIT_SESSION'
        key=session,tx
        if rrh in groups[key]:return 'FAIL_DUP_RECEIVER_SLOT'
        groups[key].add(rrh)
        seq=path.split('/')
        if len(seq)!=4 or seq[:3]!=['sigmfs',session,rrh] or not seq[-1].endswith('.sigmf-data'):
            return 'FAIL_WRONG_SESSION_OR_RECEIVER'
        if any(s in ('','.','..') for s in seq) or '\\' in path:return 'FAIL_WRONG_SESSION_OR_RECEIVER'
        if path not in files:return 'FAIL_MEMBER_NOT_FOUND'
        if start<0 or count<1 or start+count>files[path]:return 'FAIL_SAMPLE_BOUNDARY'
    if not groups or any(value!=ROSTER for value in groups.values()):return 'FAIL_INCOMPLETE_ROSTER'
    if len({fold for *_,fold in rows})<2:return 'FAIL_NO_INDEPENDENT_SPLIT'
    return 'DRY_MANIFEST_ONLY'

def main():
    r={'hard_cap':True,'uri':TARGET,'redirect':False,'status':206,'range':'bytes 99978-99999/100000','len':22,'encoding':'identity','headers_bytes':192}
    cases=[
      ({},'DRY_HTTP_SHAPE_ONLY'),({'hard_cap':False},'NO_TRANSPORT_WIRE_CAP'),
      ({'redirect':True},'ABORT_ROUTE_DRIFT'),({'status':200},'ABORT_NON_206'),
      ({'headers_bytes':10000},'ABORT_HEADERS_BUDGET'),({'encoding':'gzip'},'ABORT_ENCODING'),
      ({'range':'bytes 99978-99999/*'},'ABORT_CONTENT_RANGE'),
      ({'range':'bytes 0-21/100000'},'ABORT_SUFFIX_OR_LENGTH'),
      ({'range':'bytes 99978-99999/100000, bytes 0-21/100000'},'ABORT_CONTENT_RANGE'),
      ({'len':None},'ABORT_SUFFIX_OR_LENGTH')]
    http=[]
    for mods,answer in cases:
        result=transport(dict(r,**mods))
        assert result==answer
        http.append(result)
    rows=[[ss,tx,rrh,f'sigmfs/{ss}/{rrh}/1.sigmf-data',tx*20,8,fold]
          for ss,fold in [('A','qualification'),('B','heldout')]
          for tx in [0,1] for rrh in sorted(ROSTER)]
    files={row[3]:100 for row in rows}
    out={}
    def go(name,mod,expected):
        d=copy.deepcopy(rows);fs=dict(files)
        mod(d,fs)
        actual=manifest(d,fs)
        assert actual==expected,(name,actual)
        out[name]=actual
    go('legitimate_basename_reuse',lambda d,f:None,'DRY_MANIFEST_ONLY')
    go('missing_view',lambda d,f:d.pop(),'FAIL_INCOMPLETE_ROSTER')
    go('duplicated_slot',lambda d,f:d.append(list(d[1])),'FAIL_DUP_RECEIVER_SLOT')
    go('split_same_session',lambda d,f:[x.__setitem__(6,'heldout') for x in d[4:8]],'FAIL_SPLIT_SESSION')
    go('path_swapped_between_sessions',lambda d,f:d[0].__setitem__(3,d[8][3]),'FAIL_WRONG_SESSION_OR_RECEIVER')
    go('path_swapped_between_receivers',lambda d,f:d[0].__setitem__(3,d[1][3]),'FAIL_WRONG_SESSION_OR_RECEIVER')
    go('missing_directory_entry',lambda d,f:f.pop(d[0][3]),'FAIL_MEMBER_NOT_FOUND')
    go('span_overrun',lambda d,f:d[0].__setitem__(4,99),'FAIL_SAMPLE_BOUNDARY')
    go('units_not_validated',lambda d,f:d[0].__setitem__(4,'1.2'),'FAIL_UNVALIDATED_SAMPLE_UNITS')
    return dict(live={'status':'NO_COVERAGE','metadata_head_tool_code':28,
       'range_attempted':False,'archive_http_status':None,'archive_content_range':None,
       'archive_bytes_acquired':0,'csv_bytes_acquired':0,'iq_members_read':0},
       dry_http=http,dry_manifest=out)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
