"""Check the Lean proof directly from its source archive, including kernel replay.

Usage: python3 -I -B verification/verify-exact.py /path/to/bin/lean verification/exact-nine-sources.zip BUILD --jobs 2
BUILD must be new. Pass --resume to continue a previous run on the same archive.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

def digest(data):
    return sha256(data).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean',type=Path)
    parser.add_argument('archive',type=Path)
    parser.add_argument('build',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--resume',action='store_true')
    args=parser.parse_args()
    if args.jobs<1:parser.error('--jobs must be positive')
    pinned_archive = 'db97b05d5112f60829285e0204829f2565b186ba87f248e7aa8558f15c922000'
    if digest(args.archive.read_bytes()) != pinned_archive:
        parser.error('source archive checksum differs from the published edition')
    lean=args.lean.resolve()
    kernel=lean.parent/'leanchecker'
    version=subprocess.run([lean,'--version'],capture_output=True,text=True,check=True).stdout.strip()
    if 'version 4.36.0' not in version or '611c117bfaf7' not in version:raise RuntimeError(version)
    out=args.build.resolve()
    out.mkdir(exist_ok=args.resume)
    source=out/'source'
    obj=out/'compiled'
    logdir=out/'logs'
    for folder in [source,obj,logdir]:folder.mkdir(exist_ok=args.resume)
    deps={}
    hashes={}
    with ZipFile(args.archive) as bundle:
        names=bundle.namelist()
        if len(names)!=len(set(names)):raise RuntimeError('duplicate archive name')
        manifest=json.loads(bundle.read('manifest.json'))
        if set(names)!={'manifest.json'}|{n+'.lean' for n in manifest['sha256']}:raise RuntimeError('archive inventory mismatch')
        for name,expected in manifest['sha256'].items():
            if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*',name):raise ValueError(name)
            data=bundle.read(name+'.lean')
            if digest(data)!=expected:raise RuntimeError(name+' source digest mismatch')
            hashes[name]=expected
            text=data.decode()
            imports=[i for line in re.findall(r'^import +([^\n]+)',text,re.M) for i in line.split()]
            if set(imports)-{'Std','Init','Std.Tactic.BVDecide'}-manifest['sha256'].keys():raise RuntimeError(name+' has an unlisted import')
            deps[name]=[i for i in imports if i in manifest['sha256']]
            p=source/(name+'.lean')
            if p.exists() and p.read_bytes()!=data:raise RuntimeError('source in use '+name)
            if not p.exists() or p.read_bytes()!=data:p.write_bytes(data)
    mark=out/'build-input.json'
    identity={'version':version,'archive_sha256':digest(args.archive.read_bytes())}
    if mark.exists() and json.loads(mark.read_text())!=identity:raise RuntimeError('use a separate build directory')
    mark.write_text(json.dumps(identity,indent=2)+'\n')
    env={**os.environ,'LEAN_PATH':str(obj),'PATH':str(lean.parent)+os.pathsep+os.defpath}
    signatures={}
    for n in TopologicalSorter(deps).static_order():
        payload=[version,hashes[n],*[signatures[d] for d in deps[n]]]
        signatures[n]=digest(json.dumps(payload).encode())
    def check(name):
        cache=logdir/(name+'.json')
        olean=obj/(name+'.olean')
        if args.resume and cache.is_file() and olean.is_file():
            old=json.loads(cache.read_text())
            if old.get('dependency_signature')==signatures[name] and old['olean_sha256']==digest(olean.read_bytes()):
                return old
        results=[]
        for stage,cmd in [('compile',[lean,'-j','1','-DwarningAsError=true','-R',source,'-o',olean,source/(name+'.lean')]),
                         ('kernel',[kernel,'--verbose',name])]:
            res=subprocess.run(cmd,env=env,cwd=obj,capture_output=True)
            data=res.stdout+res.stderr
            (logdir/(name+'.'+stage+'.log')).write_bytes(data)
            if res.returncode or b'sorryAx' in data or (stage=='kernel' and ('replaying '+name).encode() not in data):
                raise RuntimeError(name+' '+stage+' '+str(res.returncode)+' '+data[-800:].decode(errors='replace'))
            results.append(data)
        if name=='ExactMinimum':
            matches=re.findall(r"'GF16\.([\w]+)' depends on axioms: \[([^\]]*)\]",results[0].decode())
            allowed={'propext','Classical.choice','Quot.sound'}
            if {name for name,_ in matches}!={'multiplication_exact_minimum','no_multiplier_at_most_eight','exact_nine'}:
                raise RuntimeError('Missing final axiom report: '+str(matches))
            for theorem,axioms in matches:
                if {ax.strip() for ax in axioms.split(',')}-allowed:raise RuntimeError(theorem+' uses '+axioms)
        record={'module':name,'source_sha256':hashes[name],'dependency_signature':signatures[name],'olean_sha256':digest(olean.read_bytes()),
                'compile_exit':0,'kernel_exit':0,'axioms':results[0].decode().strip()}
        cache.write_text(json.dumps(record)+'\n')
        return record
    graph=TopologicalSorter(deps)
    graph.prepare()
    future={}
    queued=[]
    records=[]
    with ThreadPoolExecutor(args.jobs) as pool:
        while graph.is_active():
            queued.extend(graph.get_ready())
            while queued and len(future)<args.jobs:
                n=queued.pop(0)
                future[pool.submit(check,n)]=n
            done,_=wait(future,return_when=FIRST_COMPLETED)
            for f in done:
                n=future.pop(f)
                records.append(f.result())
                graph.done(n)
            if len(records)%50==0:print('verified',len(records),'of',len(deps),flush=True)
    report={**identity,'roots':manifest['roots'],'modules':sorted(records,key=lambda r:r['module'])}
    (out/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Verified all',len(records),'modules, including',', '.join(manifest['roots']),flush=True)
if __name__=='__main__':main()
