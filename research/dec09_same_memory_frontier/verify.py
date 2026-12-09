#!/usr/bin/env python3
"""Rebuild a physical channel join from two pinned publisher HTML pages, not RF."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / 'source'
PINS = {
    1: ('29febeb676752bac7be546331fb390190901aff5497595598f228aa92fa2eba2', 24),
    2: ('8590386e28bc2e8a8ba6a7d351cafad6f4610a0ed5da306ae989c96ad6befed1', 21),
}
FIELDS = ('csi','cfo','gt-interp-age-tachy','pos-tachy','snr','time')


def layout(part):
    pin,n = PINS[part]
    raw = (SOURCE / ('part%d.html' % part)).read_bytes()
    if sha256(raw).hexdigest() != pin:
        raise ValueError('publisher page changed; re-audit instead of repinning')
    page = raw.decode()
    start = list(re.finditer(r'<h4>Antenna [1-4]: Antenna Array ([A-D])</h4>',page))
    assert [m[1] for m in start] == list('ABCD')
    slots, geom = {}, {}
    for m in start:
        array = m[1]
        block = page[m.end():].split('</table>',1)[0]
        geometry = re.search(r'vertical spacing of ([.0-9]+)m and a\s+horizontal spacing of ([.0-9]+)m\.\s+In the dataset.s cartesian coordinate system, its center is located at \[([^]]+)\]\s+and the antenna points in direction \[([^]]+)\]',block)
        assert geometry
        geom[array] = tuple(' '.join(x.split()) for x in geometry.groups())
        assert 'Antenna Channel Assignments' in block
        table = block.split('Antenna Channel Assignments',1)[1]
        rows = re.findall(r'<tr>(.*?)</tr>',table,re.S)
        assert len(rows) == 2
        for i,row in enumerate(rows,1):
            cells = re.findall(r'<td\b[^>]*>(.*?)</td>',row,re.S)
            assert len(cells) == 4
            for j,cell in enumerate(cells,1):
                if cell.strip().isdigit():
                    slots['%s%d%d' % (array,i,j)] = int(cell)
                else:
                    assert 'No CSI for this antenna' in cell
    assert sorted(slots.values()) == list(range(n))
    assert ('(%d, 1024, 2)' % n) in page
    names = sorted(set(re.findall(r'dichasus-(cf\d\d)\.tfrecords',page)))
    assert [f for f in FIELDS if '"%s"' % f not in page] == []
    return slots,geom,names


first,gfirst,parents1 = layout(1)
second,gsecond,parents2 = layout(2)
assert gfirst == gsecond
assert parents1 == ['cf12'] and parents2 == ['cf13','cf14','cf15','cf16','cf20']
by_first = {col:slot for slot,col in first.items()}
by_second = {col:slot for slot,col in second.items()}
overlap = sorted(first.keys() & second.keys())
same,within,cross = [],[],[]
for key in sorted(by_first.keys() & by_second.keys()):
    a,b = by_first[key],by_second[key]
    (same if a == b else within if a[0] == b[0] else cross).append(key)

def by_array(slots):
    count = Counter(s[0] for s in slots)
    return {name:count[name] for name in 'ABCD'}

assert (len(overlap),len(same),len(within),len(cross)) == (21,2,4,15)
assert sorted(first.keys()-second.keys()) == ['C11','D14','D21']
assert not second.keys()-first.keys()
assert same == [0,1] and (by_first[2],by_second[2]) == ('C11','A22')
assert (first['D12'],second['D12']) == (6,5)
assert set(second[s] for s in second if s[0] in 'ABCD') == set(range(21))
print(json.dumps({
    'metadata_only': True,
    'layout_sources': {f'part{i}': {'sha256': PINS[i][0], 'tensor_channels': PINS[i][1]}
                       for i in (1,2)},
    'identical_documented_centers_orientations_spacings': gfirst == gsecond,
    'declared_fields': sorted(FIELDS),
    'part1_parents': parents1, 'part2_parents': parents2,
    'documented_slots': {'part1':by_array(first), 'part2':by_array(second),
                         'physical_overlap':by_array(overlap)},
    'old_only_slots': sorted(first.keys()-second.keys()),
    'new_only_slots': sorted(second.keys()-first.keys()),
    'same_integer_channel': {'same_slot': same, 'other_slot_same_array':within, 'other_array':cross},
    'physical_overlap': {s:[first[s],second[s]] for s in overlap},
    'example_invalid_identity_join': {'index':2, 'part1_slot':by_first[2], 'part2_slot':by_second[2]},
    'example_correct_physical_join': {'slot':'D12', 'part1_index':first['D12'], 'part2_index':second['D12']},
},indent=2))
