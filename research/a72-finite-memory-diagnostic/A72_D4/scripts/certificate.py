"""制作可单独查阅的 JSON 证书。原始证书仍在 inputs, results, review 中。"""
import json,hashlib,time
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def get(name):return json.loads((root/name).read_bytes())
data={'id':'A72-D4-v1',
      'scope_zh':'仅人工离散通道和抽象查表。没有真实 I/Q 样本、硬件容量断言或可实现性结论。',
      'key_zh':{
       'order':'观测 0 至 3 是 H，4 至 7 是 L。两段词序号 i*m+j。问题次序为首位、次位、异或。动作次序为答 0、答 1、拒答。所有分数为精确值。',
       'checks':'single 单段，pos2 两段逐位置，avg2 每词每问题向量内的两位均值。D 取等合格。主表作为人工例题，两个盲表为非实测分层对照。',
       'encoding':'按词序号查唯一标签，decoder[标签][位置][问题][动作] 给概率。audit 是冻结上界的实算风险，frontier 为主表揭盲后另证的极小极大风险。',
       'pairs':'clique 为互斥打包，pair_proofs 对每对词给共同问题及等权对手界。family 是全部极大可行集合，十六进制 word_mask 第 i 个低位表示词 i 是否属于该集。',
       'limits':'算法与进程独立，作者相同。不得将重复检查或合成通道当成真实独立样本。'},
      'protocol':get('protocol.json'),'freeze':get('records/freeze.json'),'receipt':get('records/blind_receipt.json'),
      'cases':{nm:get('results/'+nm+'.json') for nm in ('main','B1','B2')},
      'frontier':get('results/frontier.json'),
      'illustrative_controls':{nm:[{k:z[k] for k in ('rule','D','K','alpha','coarse','bits','lower')} for z in get('results/'+nm+'.json')['checks']] for nm in ('H_only','class_only','one_bit','cheaper_refusal','near_boundary','snapped')}}
out=root/'A72_D4_certificate.json'
out.write_text(json.dumps(data,sort_keys=True,ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
assert get(out.name)==data
print(out.name,out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest(),'CPU',time.process_time())
