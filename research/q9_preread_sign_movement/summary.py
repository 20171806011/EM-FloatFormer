"""Join already-scored deployment outputs; no fit, tuning or modification."""
import json,sys
from pathlib import Path
o=Path(sys.argv[1])
records=[json.loads((o/f"score{g}.json").read_text()) for g in [3,1,2]]
reg=json.loads((o/"REGISTERED.json").read_text())
assert [x["env"] for x in records]==[x["environment"] for x in reg]
assert [x["commit_sha256"] for x in records]==[x["commit_sha256"] for x in reg]
m=[x["policy"]["main"]["net"] for x in records]
c=[x["policy"]["old_conf"]["net"] for x in records]
print(json.dumps({"folds":records,"promotion_rule_pass":all(z>=0 for z in m) and
                  any(z>0 for z in m) and all(x>=y for x,y in zip(m,c))},
                 sort_keys=True,indent=2,allow_nan=False))
