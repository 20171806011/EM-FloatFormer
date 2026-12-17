"""Tokenizer-only bridge for the official base Qwen2.5-0.5B release. No model code."""
import hashlib,json,pathlib,sys
from jinja2 import Environment, StrictUndefined
from tokenizers import Tokenizer

def run(workdir):
    req=json.load(sys.stdin)
    assets={}
    for name in ['tokenizer.json','tokenizer_config.json','config.json']:
        assets[name]=json.loads((workdir/name).read_bytes())
    # Hashes identify the actual public tokenizer assets, not repository files.
    provenance={name:hashlib.sha256((workdir/name).read_bytes()).hexdigest() for name in assets}
    tok=Tokenizer.from_file(str(workdir/'tokenizer.json'))
    cfg=assets['tokenizer_config.json']
    template=Environment(undefined=StrictUndefined).from_string(cfg['chat_template'])
    tail='<|im_end|>\n<|im_start|>assistant\n'
    def encode(x):
        return tok.encode(x,add_special_tokens=False).ids
    if assets['config.json'].get('eos_token_id')!=151643 or tok.token_to_id('<|endoftext|>')!=151643 or tok.token_to_id('<|im_start|>')!=151644 or tok.token_to_id('<|im_end|>')!=151645:
        raise ValueError('Assets do not have fixed Qwen2.5-0.5B base control IDs')
    if req.get('expectedAssets')!=provenance:
        raise ValueError('Tokenization assets do not match approved fixed official base revision')
    special_ids=sorted(int(k) for k,v in cfg['added_tokens_decoder'].items() if v.get('special'))
    if any(a not in special_ids for a in (151643,151644,151645)):
        raise ValueError('Inconsistent official special IDs')
    result=[]
    for x in req['rows']:
        # We compare split construction with the official template, then tokenize
        # complete official text and assert the actual boundary; no char fallback.
        pre=x['pre']; late=x['late']; system=x['system']; options=x['options']
        whole=template.render(messages=[{'role':'system','content':system},{'role':'user','content':pre+late}],tools=None,add_generation_prompt=True)
        prefix_text='<|im_start|>system\n'+system+'<|im_end|>\n<|im_start|>user\n'+pre
        suffix_text=late+tail
        if whole!=prefix_text+suffix_text:
            raise ValueError('Production render did not reproduce the fixed official no-tool template')
        prefix,suffix,full=encode(prefix_text),encode(suffix_text),encode(whole)
        if prefix+suffix!=full:
            raise ValueError('BPE crossed the prospective parent/late-question boundary')
        labels={}
        for c in options:
            ids=encode(whole+c)
            if ids[:-1]!=full or len(ids)!=len(full)+1:
                raise ValueError('Choice is not a context-exact single token: '+c)
            labels[c]=ids[-1]
        if len(set(labels.values()))!=len(labels):
            raise ValueError('Overlapping label tokens')
        result.append({'prefixIds':prefix,'suffixIds':suffix,'choices':labels, 'fullCount':len(full)})
    attempts=req.get('decodeExamples',{})
    decoding={}
    for label,ids in attempts.items():
        valid=[type(i) is int and tok.id_to_token(i) is not None for i in ids]
        decoding[label]={'known':valid,'raw':tok.decode(ids,skip_special_tokens=False) if all(valid) else None}
    json.dump({'assets':provenance,'officialEos':151643,'chatMLStop':151645,'specialIds':special_ids,'rows':result,'decoded':decoding},sys.stdout,separators=(',',':'))

if __name__=='__main__':
    try:
        run(pathlib.Path(sys.argv[1]))
    except Exception as e:
        print(str(e),file=sys.stderr)
        raise SystemExit(2)
