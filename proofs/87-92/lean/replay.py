"""Rebuild all supplement modules in a fresh directory. No network or package installation."""
from pathlib import Path
import argparse,os,subprocess,tempfile,re,shutil,hashlib
def require(test,msg):
    if not test:
        raise RuntimeError(msg)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin',required=True,type=Path,help='Directory with Lean 4.36.0 and leanchecker')
    ap.add_argument('--packages',type=Path,help='Prebuilt .lake/packages directory. Needed for Envelope and Bridge.')
    ap.add_argument('--core-only',action='store_true',help='Check the four integer modules without Mathlib')
    args=ap.parse_args()
    binpath=args.bin.resolve()
    root=Path(__file__).resolve().parent
    suffix='.exe' if os.name=='nt' else ''
    lean=binpath/('lean'+suffix)
    checker=binpath/('leanchecker'+suffix)
    require('version 4.36.0,' in subprocess.check_output([lean,'--version'],text=True),'Lean version mismatch')
    modules=['Seven','Johnson','Tail','Mixability']
    libs=[]
    if not args.core_only:
        require(args.packages is not None,'Specify --packages or --core-only')
        pkg=args.packages.resolve()
        rev=subprocess.check_output(['git','-C',pkg/'mathlib','rev-parse','HEAD'],text=True).strip()
        require(rev=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842','Wrong Mathlib revision')
        libs=[p/'.lake/build/lib/lean'for p in sorted(pkg.iterdir())if(p/'.lake/build/lib/lean').is_dir()]
        modules.extend(['Envelope','Bridge'])
    with tempfile.TemporaryDirectory(prefix='math-check-') as tmp:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tmp]+libs)),LEAN_NUM_THREADS='1')
        for m in modules:
            path=root/(m+'.lean')
            text=path.read_text(encoding='utf-8')
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac|implemented_by)\b',text),'Unexpected proof directive')
            shutil.copyfile(path,Path(tmp)/path.name)
            print(m,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
            result=subprocess.run([lean,'-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=tmp,env=env,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(result.stdout,flush=True)
            result.check_returncode()
            names=re.findall(r'^#print axioms (\S+)',text,re.M)
            decls=re.findall(r'^theorem (\w+)',text,re.M)
            require(sorted(v.split('.')[-1]for v in names)==sorted(decls) and names,'Report every theorem')
            for name in names:
                lines=[s for s in result.stdout.splitlines() if "'"+name+"'" in s]
                require(len(lines)==1,'Missing report for '+name)
                if 'does not depend on any axioms' in lines[0]:
                    continue
                match=re.search(r'depends on axioms: \[(.*)\]',lines[0])
                require(m in ('Envelope','Bridge') and match and set(match[1].split(', '))<={'propext','Classical.choice','Quot.sound'},'Unexpected axioms')
            subprocess.run([checker,'-v',m],cwd=tmp,env=env,check=True)
            print('PASS',m,len(names),flush=True)
if __name__=='__main__':
    main()
