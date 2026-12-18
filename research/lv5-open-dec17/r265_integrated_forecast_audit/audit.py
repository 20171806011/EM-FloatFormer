from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
n=4
words=list(product((0,1),repeat=2*n))
labels=Counter(w[:n] for w in words)
assert len(labels)==2**n and set(labels.values())=={2**n}
p=F(1,4); first=F(1); L=p; e=(1-p)/2
print(json.dumps({"payload_words":len(words),"uniform_archive_labels":len(labels),
                  "first_clear_per_pair":str(first),"resend_clear_per_pair":str(L),
                  "total_of_two_clears":str(first+L),"late_error":str(e)},separators=(",",":")))
