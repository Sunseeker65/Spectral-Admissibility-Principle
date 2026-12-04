"""Strict source and axiom-report coverage, with no accepted sorryAx."""
import hashlib
import os
import re
from pathlib import Path
from collections import Counter

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = set()
for path, ns, count in [('Lemniscatic.lean','LemScalar',405),('SAP.lean','SAP',27)]:
    s = Path(path).read_text()
    names = re.findall(r'^theorem\s+(\w+)', s, re.M)
    reports = re.findall(r'^#print axioms ('+ns+r'\.\w+)$', s, re.M)
    assert len(names)==len(set(names))==count, (path,len(names))
    assert len(reports)==len(set(reports))==count, (path,len(reports))
    assert set(reports)=={ns+'.'+n for n in names}, path
    expected.update(reports)
    print(path, 'SHA256', hashlib.sha256(Path(path).read_bytes()).hexdigest())
logpath = Path(os.environ['SAP_LOG'])
log = logpath.read_text()
reports = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
counts = Counter(n for n,_ in reports)
invalid = {n: sorted({x.strip() for x in deps.split(',') if x.strip()}-allowed) for n,deps in reports if {x.strip() for x in deps.split(',') if x.strip()}-allowed}
print('Unique reports:',len(counts),'/',len(expected))
print('Missing:',sorted(expected-set(counts)))
print('Unexpected:',sorted(set(counts)-expected))
print('Duplicates:',{n:c for n,c in counts.items() if c!=1})
print('Forbidden dependencies:',invalid)
assert not invalid
assert set(counts)==expected and len(reports)==432 and all(c==1 for c in counts.values())
assert os.environ['glt_status']=='0' and os.environ['sap_status']=='0'
with logpath.open('a') as f: f.write('\nAll 432 theorem dependency reports accepted (405 GLT + 27 SAP).\n')
print('All 432 theorem dependency reports accepted (405 GLT + 27 SAP).')
