"""Compile and replay the supplied Lean modules against prebuilt dependencies.
Uses no package manager or network access. Run from an unpacked copy.
"""
import argparse, os, subprocess, re, hashlib, tempfile
from pathlib import Path

PIN="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
BASE=Path(__file__).resolve().parent
def require(b,msg):
    if not b: raise ValueError(msg)

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--bin",type=Path,required=True,help="Lean 4.36.0 binaries")
    arg.add_argument("--packages",type=Path,required=True,help="Directory containing a pinned mathlib checkout and prebuilt dependencies")
    a=arg.parse_args()
    pkg=a.packages.resolve()
    suffix=".exe" if os.name=="nt" else ""
    lean=a.bin.resolve()/("lean"+suffix)
    checker=a.bin.resolve()/("leanchecker"+suffix)
    version=subprocess.check_output([lean,"--version"],encoding="utf8").strip()
    print(version,flush=True)
    require("version 4.36.0," in version,"Version mismatch")
    rev=subprocess.check_output(["git","-C",pkg/"mathlib","rev-parse","HEAD"],encoding="utf8").strip()
    require(rev==PIN,"Mathlib commit mismatch")
    print("mathlib",rev,flush=True)
    paths=[p/".lake/build/lib/lean" for p in sorted(pkg.iterdir()) if p.is_dir()]
    require((pkg/"mathlib/.lake/build/lib/lean/Mathlib").is_dir(),"Need prebuilt mathlib")
    modules=["Scalar","Elimination"] + sorted(p.stem for p in BASE.glob("*.lean") if p.stem not in {"Scalar","Elimination"})
    with tempfile.TemporaryDirectory(prefix="p44-") as tmp:
        env=os.environ.copy()
        env["LEAN_PATH"]=os.pathsep.join([tmp]+[str(p) for p in paths if p.is_dir()])
        def run(args):
            proc=subprocess.run(args,cwd=BASE,env=env,encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(proc.stdout,end="",flush=True)
            proc.check_returncode()
            return proc.stdout
        for m in modules:
            f=BASE/(m+".lean")
            print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
            out=run([lean,"-DwarningAsError=true","-o",str(Path(tmp)/(m+".olean")),f.name])
            names=re.findall(r'(?m)^#print axioms\s+([\w.]+)',f.read_text(encoding="utf8"))
            reports=re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]*)\]",out)
            require(names and all(any(t==n or t.endswith("."+n) for t,_ in reports) for n in names),"Missing axiom report")
            for t,keys in reports:
                require(set(" ".join(keys.split()).split(", ")) <= {"propext","Classical.choice","Quot.sound"},t)
        for m in modules:
            out=run([checker,"-v",m])
            require("replaying "+m in out,"Missing replay confirmation")
    print("PASS",", ".join(modules))
if __name__=="__main__": main()
