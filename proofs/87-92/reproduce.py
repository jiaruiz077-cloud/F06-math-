"""Finite checks for six preprints. Python 3.10 or later. No downloads."""
from pathlib import Path
import argparse, ast, hashlib, json, os, shutil, subprocess, sys, tempfile

here=Path(__file__).resolve().parent
def digest(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended',action='store_true',help='Also run the SymPy and NumPy checks')
    arg=parser.parse_args()
    expected=json.loads((here/'expected.json').read_text(encoding='utf8'))
    table={}
    env=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    for label,ref in expected.items():
        i,script,*args=label.split()
        if not arg.extended and script in ('repair_fixture','check_sturm'):
            print('SKIP',label,'(use --extended)')
            continue
        if not (i.isdecimal() and script.isidentifier() and args in ([],['5'],['8'])):
            raise ValueError(label)
        code=here/'checks'/i/(script+'.py')
        with tempfile.TemporaryDirectory(prefix='finite-check-') as folder:
            shutil.copyfile(code,Path(folder)/code.name)
            flags=args+['--out','selection.json'] if args else []
            output=subprocess.check_output([sys.executable,'-I','-B','-X','utf8',code.name,*flags],
                                           cwd=folder,env=env,encoding='utf8',timeout=300)
            files=list(Path(folder).glob('*.json'))
            if len(files)==1:
                obj=json.loads(files[0].read_text(encoding='utf8'))
                if script=='repair_fixture':
                    obj=obj['rows']
            elif script=='check_finite_field_bounds':
                obj=ast.literal_eval(output)
            elif script in ('verify_meester','check_sturm'):
                if 'passed' not in output.lower():
                    raise ValueError(label)
                obj=output.strip().splitlines()
            else:
                obj=json.loads(output)
            if digest(obj)!=ref:
                raise ValueError(label+' result mismatch: '+digest(obj))
            table[label]=obj
            print('PASS',label,flush=True)
    if table['87 johnson_certificate']['polys']!=table['87 direct_coefficients']:
        raise ValueError('Interpolation and direct expansion disagree')
    if len(table)!=(13 if arg.extended else 11):
        raise ValueError('Unexpected test count')
    print('Verified',len(table),'results and both Johnson coefficient calculations.')
if __name__=='__main__':
    main()
