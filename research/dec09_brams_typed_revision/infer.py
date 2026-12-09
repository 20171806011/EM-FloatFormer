"""Report one requested record; no grammar, prompts tuned on data or multiple attempts."""
import json,os
from pathlib import Path
from urllib.request import Request,urlopen,build_opener,ProxyHandler
SYS='You report records from a radio log. Each record has a letter and a two-digit evidence tile, written together as LETTER@NN. A replacement supersedes its earlier record. Reply with ONLY the requested current record in exactly that format.'
KEY=('First','Second')
def text(read,k,patch=None):
    msg=f'Radio log:\nFirst: {read[0]}\nSecond: {read[1]}'
    if patch: msg+=f'\nReplacement: {KEY[patch[0]]}: {patch[1]}'
    return msg+f'\nWhat is the current {KEY[k]} record?'
def asks(f):
    ix={(r['id'],r['world']):r for r in f['states']}
    for r in f['states']:
        for q in range(2): yield text(r['read'],q)
    for e in f['edges']:
        for q in range(2):yield text(ix[e['id'],e['old']]['read'],q,(e['key'],e['patch']))
def run():
    f=json.loads(Path('fixtures.json').read_text())
    opener=build_opener(ProxyHandler({}));url=os.environ.get('LLAMA_URL','http://127.0.0.1:18776')+'/v1/chat/completions'
    with open('outputs.jsonl','w') as out:
        for t in sorted(set(asks(f))):
            msgs=[dict(role='system',content=SYS),dict(role='user',content=t)]
            data=dict(messages=msgs,temperature=0,seed=72819,max_tokens=16,cache_prompt=False)
            req=Request(url,json.dumps(data).encode(),headers={'Content-Type':'application/json'})
            with opener.open(req,timeout=60) as resp: c=json.load(resp)['choices'][0]
            out.write(json.dumps(dict(messages=msgs,answer=c['message']['content'],finish=c['finish_reason']))+'\n');out.flush()
if __name__=='__main__':run()
