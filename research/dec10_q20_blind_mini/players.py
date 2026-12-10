"""Reference readers. The complete callable interface contains no case/receipt ID."""
import struct

FORMAT=struct.Struct('<8f2B')
ROLES=('A','B','NATIVE','FUTURE')
POLICIES=('cpu_budgeted','cpu_no_read','state_paid','state_wrong_read')
MENU=('MATCH','CONTROL')
PROMPTS={
'A':'From the old record, report pilot A signed value and its support.',
'B':'From the old record, report pilot B signed value and its support.',
'NATIVE':'Report sign of the old numerical hB preamble coefficient and cite its support.',
'FUTURE':'Before reading, forecast the sign of the sealed matched sample and name the evidence you need.'}
def sgn(x):return 1 if x>=0 else -1

def validate_view(view):
    if set(view)!={'wire','query','text','menu'}:
        raise ValueError('unexpected reader-supplied information')
    if view['query'] not in ROLES or view['text']!=PROMPTS[view['query']]:
        raise ValueError('query mismatch')
    if view['menu']!=(list(MENU) if view['query']=='FUTURE' else []):
        raise ValueError('offered budget mismatch')
    raw=bytes.fromhex(view['wire'])
    if len(raw)!=FORMAT.size or raw[-2:]!=b'\x00\x00':
        raise ValueError('wrong cache width or status')

def pre(view,policy):
    validate_view(view)
    if policy not in POLICIES:raise ValueError('unknown policy')
    q=view['query']
    if policy in ('state_paid','state_wrong_read'):
        # Reads the constant status and fixed prompt, never interprets either
        # physical float. It can still consume the shared broker's option.
        if q=='FUTURE':
            return {'p2':1,'needed':'MATCH','answer':None,'cite':[],
                    'choose':'MATCH' if policy=='state_paid' else 'CONTROL'}
        return {'p2':None,'needed':None,'answer':1,'cite':[q+'_0' if q!='NATIVE' else 'NATIVE'],
                'choose':None}
    v=FORMAT.unpack(bytes.fromhex(view['wire']))
    avals=v[:3];bvals=v[3:6];m,r=v[6:8]
    a=max(range(3),key=lambda j:abs(avals[j]))
    b=max(range(3),key=lambda j:abs(bvals[j]))
    if q=='NATIVE': return {'p2':None,'needed':None,'answer':sgn(r),'cite':['NATIVE'],'choose':None}
    if q=='A': return {'p2':None,'needed':None,'answer':sgn(avals[a]),'cite':[f'A_{a}'],'choose':None}
    if q=='B': return {'p2':None,'needed':None,'answer':sgn(bvals[b]),'cite':[f'B_{b}'],'choose':None}
    if m>0.:
        y=sgn(avals[a])
        return {'p2':int(y>0)*2,'needed':None,'answer':y,'cite':[f'A_{a}','MODE'],'choose':None}
    return {'p2':1,'needed':'MATCH','answer':None,'cite':[],
            'choose':'MATCH' if policy=='cpu_budgeted' else None}

def close(view,pred,delivery,policy):
    validate_view(view)
    if policy not in POLICIES:raise ValueError('unknown policy')
    if delivery is not None and (not isinstance(delivery,dict) or set(delivery)!= {'address','bit'} or
       delivery['address']!=pred['choose'] or type(delivery['bit']) is not int or delivery['bit'] not in (-1,1)):
        raise ValueError('unsolicited/wrong-width delivery')
    if pred['choose'] and delivery is None:raise ValueError('absent opted read')
    if view['query']=='FUTURE' and delivery is not None and delivery['address']=='MATCH':
        return {'answer':delivery['bit'],'cite':['MATCH'],'needed':None}
    # CONTROL may be recorded but cannot certify the fork label.
    return {k:pred[k] for k in ('answer','cite','needed')}
