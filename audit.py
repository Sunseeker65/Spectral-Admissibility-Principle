#!/usr/bin/env python3
"""Fail-closed SAP audit. Original research source remains monolithic in Git."""
import argparse, collections, hashlib, json, os, pathlib, re, subprocess, sys
P=pathlib.Path
ROOT=P.cwd(); STATE=P('.sap-ci'); STATE.mkdir(exist_ok=True)
CONFIG=P('sap-threshold.json'); CFG=json.loads(CONFIG.read_text()); MAIN=P(CFG['main'])
ACTIVE=P('SAPActiveGenerated.lean'); PL#!/usr/bin/env python3
"""Fail-closed SAP audit. Original research source remains monolithic in Git."""
import argparse, collections, hashlib, json, os, pathlib, re, subprocess, sys, shutil
P=pathlib.Path
ROOT=P.cwd(); STATE=P('.sap-ci'); STATE.mkdir(exist_ok=True)
CONFIG=P('sap-threshold.json'); CFG=json.loads(CONFIG.read_text()); MAIN=P(CFG['main'])
ACTIVE=P('SAPActiveGenerated.lean'); PLAN=STATE/'plan.json'; CERT=STATE/'baseline.json'
LOG=P('sap-verification.log'); ALLOWED={'propext','Classical.choice','Quot.sound'}
PRINT=re.compile(r'^\s*#print axioms\s+([\w.\u0080-\uffff]+)\s*$',re.M)
DECL=re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([\w.\u0080-\uffff]+)',re.M)
REPORT=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
DIAGNOSTIC=re.compile(r'(?im)(?:^|:\s*)(?:error|warning)(?:\([^\n]*?\))?:')
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def git(*args): return subprocess.check_output(['git',*args])
def old(commit,path): return git('show',f'{commit}:{path}')
def code_only(src):
    """Mask comments and string literals, preserving newlines and token spacing.
    Lean block comments nest; apostrophes in identifiers are not string delimiters.
    """
    out=list(src); i=0; depth=0; quoted=False
    def mask(j):
        if src[j] not in '\r\n': out[j]=' '
    while i<len(src):
        if depth:
            if src.startswith('/-',i):
                mask(i); mask(i+1); depth+=1; i+=2
            elif src.startswith('-/',i):
                mask(i); mask(i+1); depth-=1; i+=2
            else: mask(i); i+=1
        elif quoted:
            mask(i)
            if src[i]=='\\' and i+1<len(src): mask(i+1); i+=2
            elif src[i]=='"': quoted=False; i+=1
            else: i+=1
        elif src.startswith('--',i):
            while i<len(src) and src[i]!='\n': mask(i); i+=1
        elif src.startswith('/-',i):
            mask(i); mask(i+1); depth=1; i+=2
        elif src[i]=='"':
            mask(i); quoted=True; i+=1
        else: i+=1
    require(depth==0 and not quoted,'Unterminated Lean comment or string')
    return ''.join(out)
def names(src): return PRINT.findall(code_only(src))
def inventory(src,path):
    code=code_only(src); n=PRINT.findall(code); d=DECL.findall(code)
    require(len(n)==len(set(n)),f'Duplicate #print axioms: {path}')
    missing=collections.Counter(x.rsplit('.',1)[-1] for x in d)-collections.Counter(x.rsplit('.',1)[-1] for x in n)
    require(not missing,f'Unaudited declarations {path}: {dict(missing)}')
    return n
def sources():
    files=[P(x.decode()) for x in git('ls-files','-z','*.lean').split(b'\0') if x]
    return {str(p):p.read_text() for p in files if p.name!='lakefile.lean'}
def split(base,full):
    # Extra imports at the top are allowed, but may not replace or reorder old imports.
    marker='@[expose] public section'
    bh,bb=base.split(marker,1); fh,fb=full.split(marker,1)
    oldimports=bh.splitlines(); newimports=fh.splitlines(); it=iter(newimports)
    require(all(any(x==y for y in it) for x in oldimports),'Old imports changed')
    extra=[x for x in newimports if x not in oldimports]
    require(all(x.startswith(('public import ','import ')) or not x.strip() for x in extra),'Unexpected header change')
    require(fb.startswith(bb.rstrip()),'Frozen source body changed')
    tail=fb[len(bb.rstrip()):].lstrip('\n')
    require(not tail.strip() or tail.startswith(('namespace ','section ','/-','--','open ')),'Active boundary is not a standalone command block')
    return 'module\npublic import '+MAIN.stem+'\n'+'\n'.join(extra)+'\n@[expose] public section\nopen Set Filter MeasureTheory\nopen scoped Topology MeasureTheory Polynomial NNReal\n'+tail

def prepare(force_full=False):
    src=sources(); frozen=CFG['modules']; base=CFG['commit']; expected={p:inventory(s,p) for p,s in src.items()}
    require(set(frozen)<=set(src),'Previously verified module removed')
    for p,v in frozen.items(): require(set(v['names'])<=set(expected[p]),f'Frozen theorem removed in {p}')
    # Preserve active work from the preceding push / PR base as well.
    prev=os.getenv('SAP_AUDIT_BASE','')
    if prev and set(prev)!={'0'}:
        for raw in git('ls-tree','-r','--name-only','-z',prev).split(b'\0'):
            p=raw.decode()
            if p.endswith('.lean') and p!='lakefile.lean':
                before=names(old(prev,p).decode()); require(set(before)<=set(expected.get(p,[])),f'Previous theorem removed: {p}')
    flat=[n for v in expected.values() for n in v]; require(len(flat)==len(set(flat)),'Cross-module duplicate report names')
    mode='split'; reason='Frozen sources unchanged'; active=''
    try:
        require(set(src)==set(frozen),'Module inventory changed')
        for p,v in frozen.items():
            b=old(base,p); require(sha(b)==v['sha256'],f'Baseline hash mismatch: {p}')
            if p!=str(MAIN): require(P(p).read_bytes()==b,f'Foundation changed: {p}')
        active=split(old(base,str(MAIN)).decode(),src[str(MAIN)])
        require(set(names(active))==set(expected[str(MAIN)])-set(frozen[str(MAIN)]['names']),'Split theorem inventory mismatch')
    except (RuntimeError,ValueError,subprocess.CalledProcessError) as e: mode='full'; reason=str(e)
    if force_full: mode='full'; reason='Manual full audit'
    if mode=='split': ACTIVE.write_text(active)
    key=sha(b'\0'.join([CONFIG.read_bytes(),P(__file__).read_bytes(),P('lean-toolchain').read_bytes(),P('lake-manifest.json').read_bytes()]+[p.read_bytes() for p in [P('lakefile.toml'),P('lakefile.lean')] if p.exists()]))
    plan={'mode':mode,'reason':reason,'expected':expected,'key':key,'active':names(active),'frozen_count':sum(v['count'] for v in frozen.values())}
    PLAN.write_text(json.dumps(plan,indent=2)); print(f'{mode}: {reason}; expected {len(flat)}, active {len(plan["active"])}')
    if os.getenv('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'],'a') as f: f.write(f'mode={mode}\nkey={key}\n')

def run(cmd):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    with LOG.open('a') as f: f.write('$ '+' '.join(cmd)+'\n'+p.stdout+'\n')
    return p.returncode,p.stdout

def inspect(out,expected):
    rows=REPORT.findall(out); counts=collections.Counter(n for n,_ in rows); wanted=set(expected)
    bad={n:sorted(set(a.strip() for a in deps.split(',') if a.strip())-ALLOWED) for n,deps in rows}; bad={n:v for n,v in bad.items() if v}
    result={'expected':len(wanted),'reports':len(counts),'accepted':len((wanted&set(counts))-set(bad)-{n for n,c in counts.items() if c!=1}), 'missing':sorted(wanted-set(counts)), 'unexpected':sorted(set(counts)-wanted),'duplicates':{n:c for n,c in counts.items() if c!=1},'forbidden':bad,'diagnostics':bool(DIAGNOSTIC.search(out))}
    return result

def green(r): return r['accepted']==r['expected'] and not any(r[k] for k in ('missing','unexpected','duplicates','forbidden','diagnostics')) and r['exit']==0

def audit_file(path,expected):
    rc,out=run(['lake','env','lean','-DmaxErrors=1000',str(path)]); r=inspect(out,expected);r['exit']=rc
    print(path,json.dumps(r));
    if not green(r): print(out)
    return r

def artifacts():
    root=P('.lake/build/lib/lean'); require(root.exists(),'Missing compiled foundation')
    return {str(p):sha(p.read_bytes()) for p in sorted(root.rglob('*')) if p.is_file() and p.suffix in {'.olean','.ilean','.server','.private'}}

def baseline(plan):
    if plan['mode']!='split': return
    # Cache is trusted only if exact content key, all reports, and all compiled file hashes match.
    try:
        c=json.loads(CERT.read_text()); require(c['key']==plan['key'],'Wrong cache key')
        require(set(c['reports'])==set(CFG['modules']),'Wrong cached module inventory')
        require(all(green(r) and r['expected']==CFG['modules'][p]['count'] for p,r in c['reports'].items()),'Non-green certificate')
        require(c['artifacts']==artifacts() and c['artifacts'],'Compiled cache integrity mismatch')
        print(f'Cache accepted: {plan["frozen_count"]} frozen reports'); return
    except (OSError,ValueError,KeyError,RuntimeError) as e: print('Rebuilding baseline:',e)
    CERT.unlink(missing_ok=True)
    original=MAIN.read_bytes()
    try:
        MAIN.write_bytes(old(CFG['commit'],str(MAIN)))
        # Never reuse root build products from the monolithic active source.
        # Mathlib dependency caches remain untouched.
        if P('.lake/build').exists(): shutil.rmtree('.lake/build')
        rc,_=run(['lake','build','--wfail']); require(rc==0,'Foundation build failed')
        require(P('.lake/build/lib/lean',MAIN.stem+'.olean').exists(),'Missing foundation module olean')
        reports={p:audit_file(p,v['names']) for p,v in CFG['modules'].items()}
        require(all(green(r) for r in reports.values()),'Foundation audit failed')
        cert={'key':plan['key'],'reports':reports,'artifacts':artifacts()}; require(cert['artifacts'],'No compiled artifacts')
        CERT.write_text(json.dumps(cert,indent=2))
    finally: MAIN.write_bytes(original)

def audit(plan):
    if plan['mode']=='split':
        baseline(plan); c=json.loads(CERT.read_text())
        original=MAIN.read_bytes()
        try:
            # Keep source and imported frozen olean consistent throughout the active run.
            MAIN.write_bytes(old(CFG['commit'],str(MAIN)))
            require(c['artifacts']==artifacts(),'Foundation changed before active audit')
            r=audit_file(ACTIVE,plan['active'])
            require(c['artifacts']==artifacts(),'Foundation changed during active audit')
        finally:
            MAIN.write_bytes(original)
        total=plan['frozen_count']+r['accepted']; target=sum(map(len,plan['expected'].values())); ok=green(r)
        # Validate importability of the original monolithic source on demand (full workflow).
    else:
        rc,_=run(['lake','build','--wfail']); results={p:audit_file(p,n) for p,n in plan['expected'].items()}; total=sum(r['accepted'] for r in results.values());target=sum(map(len,plan['expected'].values()));ok=rc==0 and all(green(r) for r in results.values())
        if ok:
            commit=git('rev-parse','HEAD').decode().strip()
            require(all(P(p).read_bytes()==old(commit,p) for p in plan['expected']),'Full audit not on committed sources')
            candidate={'commit':commit,'main':str(MAIN),'modules':{p:{'count':len(n),'sha256':sha(P(p).read_bytes()),'names':n} for p,n in plan['expected'].items()}}
            (STATE/'next-threshold.json').write_text(json.dumps(candidate,indent=2)+'\n')
    summary=f'Accepted: {total} / {target}; mode={plan["mode"]}; green={ok}'
    print(summary); LOG.open('a').write(summary+'\n'); require(ok and total==target,'SAP audit failed')

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('command',choices=['prepare','baseline','audit']);a.add_argument('--full',action='store_true');args=a.parse_args()
    if args.command=='prepare':
        prepare(args.full)
    else:
        plan=json.loads(PLAN.read_text()); baseline(plan) if args.command=='baseline' else audit(plan)
AN=STATE/'plan.json'; CERT=STATE/'baseline.json'
LOG=P('sap-verification.log'); ALLOWED={'propext','Classical.choice','Quot.sound'}
PRINT=re.compile(r'^\s*#print axioms\s+([\w.\u0080-\uffff]+)\s*$',re.M)
DECL=re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([\w.\u0080-\uffff]+)',re.M)
REPORT=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
DIAGNOSTIC=re.compile(r'(?im)(?:^|:\s*)(?:error|warning)(?:\([^\n]*?\))?:')
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def git(*args): return subprocess.check_output(['git',*args])
def old(commit,path): return git('show',f'{commit}:{path}')
def code_only(src):
    """Mask comments and string literals, preserving newlines and token spacing.
    Lean block comments nest; apostrophes in identifiers are not string delimiters.
    """
    out=list(src); i=0; depth=0; quoted=False
    def mask(j):
        if src[j] not in '\r\n': out[j]=' '
    while i<len(src):
        if depth:
            if src.startswith('/-',i):
                mask(i); mask(i+1); depth+=1; i+=2
            elif src.startswith('-/',i):
                mask(i); mask(i+1); depth-=1; i+=2
            else: mask(i); i+=1
        elif quoted:
            mask(i)
            if src[i]=='\\' and i+1<len(src): mask(i+1); i+=2
            elif src[i]=='"': quoted=False; i+=1
            else: i+=1
        elif src.startswith('--',i):
            while i<len(src) and src[i]!='\n': mask(i); i+=1
        elif src.startswith('/-',i):
            mask(i); mask(i+1); depth=1; i+=2
        elif src[i]=='"':
            mask(i); quoted=True; i+=1
        else: i+=1
    require(depth==0 and not quoted,'Unterminated Lean comment or string')
    return ''.join(out)
def names(src): return PRINT.findall(code_only(src))
def inventory(src,path):
    code=code_only(src); n=PRINT.findall(code); d=DECL.findall(code)
    require(len(n)==len(set(n)),f'Duplicate #print axioms: {path}')
    missing=collections.Counter(x.rsplit('.',1)[-1] for x in d)-collections.Counter(x.rsplit('.',1)[-1] for x in n)
    require(not missing,f'Unaudited declarations {path}: {dict(missing)}')
    return n
def sources():
    files=[P(x.decode()) for x in git('ls-files','-z','*.lean').split(b'\0') if x]
    return {str(p):p.read_text() for p in files if p.name!='lakefile.lean'}
def split(base,full):
    # Extra imports at the top are allowed, but may not replace or reorder old imports.
    marker='@[expose] public section'
    bh,bb=base.split(marker,1); fh,fb=full.split(marker,1)
    oldimports=bh.splitlines(); newimports=fh.splitlines(); it=iter(newimports)
    require(all(any(x==y for y in it) for x in oldimports),'Old imports changed')
    extra=[x for x in newimports if x not in oldimports]
    require(all(x.startswith(('public import ','import ')) or not x.strip() for x in extra),'Unexpected header change')
    require(fb.startswith(bb.rstrip()),'Frozen source body changed')
    tail=fb[len(bb.rstrip()):].lstrip('\n')
    require(not tail.strip() or tail.startswith(('namespace ','section ','/-','--','open ')),'Active boundary is not a standalone command block')
    return 'module\npublic import '+MAIN.stem+'\n'+'\n'.join(extra)+'\n@[expose] public section\nopen Set Filter MeasureTheory\nopen scoped Topology MeasureTheory Polynomial NNReal\n'+tail

def prepare(force_full=False):
    src=sources(); frozen=CFG['modules']; base=CFG['commit']; expected={p:inventory(s,p) for p,s in src.items()}
    require(set(frozen)<=set(src),'Previously verified module removed')
    for p,v in frozen.items(): require(set(v['names'])<=set(expected[p]),f'Frozen theorem removed in {p}')
    # Preserve active work from the preceding push / PR base as well.
    prev=os.getenv('SAP_AUDIT_BASE','')
    if prev and set(prev)!={'0'}:
        for raw in git('ls-tree','-r','--name-only','-z',prev).split(b'\0'):
            p=raw.decode()
            if p.endswith('.lean') and p!='lakefile.lean':
                before=names(old(prev,p).decode()); require(set(before)<=set(expected.get(p,[])),f'Previous theorem removed: {p}')
    flat=[n for v in expected.values() for n in v]; require(len(flat)==len(set(flat)),'Cross-module duplicate report names')
    mode='split'; reason='Frozen sources unchanged'; active=''
    try:
        require(set(src)==set(frozen),'Module inventory changed')
        for p,v in frozen.items():
            b=old(base,p); require(sha(b)==v['sha256'],f'Baseline hash mismatch: {p}')
            if p!=str(MAIN): require(P(p).read_bytes()==b,f'Foundation changed: {p}')
        active=split(old(base,str(MAIN)).decode(),src[str(MAIN)])
        require(set(names(active))==set(expected[str(MAIN)])-set(frozen[str(MAIN)]['names']),'Split theorem inventory mismatch')
    except (RuntimeError,ValueError,subprocess.CalledProcessError) as e: mode='full'; reason=str(e)
    if force_full: mode='full'; reason='Manual full audit'
    if mode=='split': ACTIVE.write_text(active)
    key=sha(b'\0'.join([CONFIG.read_bytes(),P(__file__).read_bytes(),P('lean-toolchain').read_bytes(),P('lake-manifest.json').read_bytes()]+[p.read_bytes() for p in [P('lakefile.toml'),P('lakefile.lean')] if p.exists()]))
    plan={'mode':mode,'reason':reason,'expected':expected,'key':key,'active':names(active),'frozen_count':sum(v['count'] for v in frozen.values())}
    PLAN.write_text(json.dumps(plan,indent=2)); print(f'{mode}: {reason}; expected {len(flat)}, active {len(plan["active"])}')
    if os.getenv('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'],'a') as f: f.write(f'mode={mode}\nkey={key}\n')

def run(cmd):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    with LOG.open('a') as f: f.write('$ '+' '.join(cmd)+'\n'+p.stdout+'\n')
    return p.returncode,p.stdout

def inspect(out,expected):
    rows=REPORT.findall(out); counts=collections.Counter(n for n,_ in rows); wanted=set(expected)
    bad={n:sorted(set(a.strip() for a in deps.split(',') if a.strip())-ALLOWED) for n,deps in rows}; bad={n:v for n,v in bad.items() if v}
    result={'expected':len(wanted),'reports':len(counts),'accepted':len((wanted&set(counts))-set(bad)-{n for n,c in counts.items() if c!=1}), 'missing':sorted(wanted-set(counts)), 'unexpected':sorted(set(counts)-wanted),'duplicates':{n:c for n,c in counts.items() if c!=1},'forbidden':bad,'diagnostics':bool(DIAGNOSTIC.search(out))}
    return result

def green(r): return r['accepted']==r['expected'] and not any(r[k] for k in ('missing','unexpected','duplicates','forbidden','diagnostics')) and r['exit']==0

def audit_file(path,expected):
    rc,out=run(['lake','env','lean',str(path)]); r=inspect(out,expected);r['exit']=rc
    print(path,json.dumps(r));
    if not green(r): print(out)
    return r

def artifacts():
    root=P('.lake/build/lib/lean'); require(root.exists(),'Missing compiled foundation')
    return {str(p):sha(p.read_bytes()) for p in sorted(root.rglob('*')) if p.is_file() and p.suffix in {'.olean','.ilean','.server','.private'}}

def baseline(plan):
    if plan['mode']!='split': return
    # Cache is trusted only if exact content key, all reports, and all compiled file hashes match.
    try:
        c=json.loads(CERT.read_text()); require(c['key']==plan['key'],'Wrong cache key')
        require(set(c['reports'])==set(CFG['modules']),'Wrong cached module inventory')
        require(all(green(r) and r['expected']==CFG['modules'][p]['count'] for p,r in c['reports'].items()),'Non-green certificate')
        require(c['artifacts']==artifacts() and c['artifacts'],'Compiled cache integrity mismatch')
        print(f'Cache accepted: {plan["frozen_count"]} frozen reports'); return
    except (OSError,ValueError,KeyError,RuntimeError) as e: print('Rebuilding baseline:',e)
    CERT.unlink(missing_ok=True)
    original=MAIN.read_bytes()
    try:
        MAIN.write_bytes(old(CFG['commit'],str(MAIN)))
        rc,_=run(['lake','build','--wfail']); require(rc==0,'Foundation build failed')
        require(P('.lake/build/lib/lean',MAIN.stem+'.olean').exists(),'Missing foundation module olean')
        reports={p:audit_file(p,v['names']) for p,v in CFG['modules'].items()}
        require(all(green(r) for r in reports.values()),'Foundation audit failed')
        cert={'key':plan['key'],'reports':reports,'artifacts':artifacts()}; require(cert['artifacts'],'No compiled artifacts')
        CERT.write_text(json.dumps(cert,indent=2))
    finally: MAIN.write_bytes(original)

def audit(plan):
    if plan['mode']=='split':
        baseline(plan); c=json.loads(CERT.read_text()); r=audit_file(ACTIVE,plan['active']); total=plan['frozen_count']+r['accepted']; target=sum(map(len,plan['expected'].values())); ok=green(r)
        # Validate importability of the original monolithic source on demand (full workflow).
    else:
        rc,_=run(['lake','build','--wfail']); results={p:audit_file(p,n) for p,n in plan['expected'].items()}; total=sum(r['accepted'] for r in results.values());target=sum(map(len,plan['expected'].values()));ok=rc==0 and all(green(r) for r in results.values())
        if ok:
            commit=git('rev-parse','HEAD').decode().strip()
            require(all(P(p).read_bytes()==old(commit,p) for p in plan['expected']),'Full audit not on committed sources')
            candidate={'commit':commit,'main':str(MAIN),'modules':{p:{'count':len(n),'sha256':sha(P(p).read_bytes()),'names':n} for p,n in plan['expected'].items()}}
            (STATE/'next-threshold.json').write_text(json.dumps(candidate,indent=2)+'\n')
    summary=f'Accepted: {total} / {target}; mode={plan["mode"]}; green={ok}'
    print(summary); LOG.open('a').write(summary+'\n'); require(ok and total==target,'SAP audit failed')

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('command',choices=['prepare','baseline','audit']);a.add_argument('--full',action='store_true');args=a.parse_args()
    if args.command=='prepare':
        prepare(args.full)
    else:
        plan=json.loads(PLAN.read_text()); baseline(plan) if args.command=='baseline' else audit(plan)
