"""Proposed clean build inside lake env, with prebuilt pinned dependencies."""
from pathlib import Path
import json, os, re, subprocess, tempfile

def review(reports):
    expected = set(re.findall(r'^#print axioms (\S+)', Path('PublicCheck.lean').read_text(encoding='utf8'), re.M))
    found = set()
    for match in re.finditer(r"'(PAP01\.\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", reports):
        found.add(match[1])
        used = {x.strip() for x in (match[2] or '').split(',') if x.strip()}
        if used - {'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('Review assumptions for '+match[1])
    if len(expected) != 307 or found != expected:
        raise RuntimeError('Inspect PublicCheck.stdout and the report format')
    print('All 307 listed declarations accounted for')

if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    if root != Path.cwd() or list(root.glob('*.olean')):
        raise RuntimeError('Start from the clean Lean source directory')
    out = Path(tempfile.mkdtemp(prefix='replay-', dir=root))
    print(out, flush=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(out), env.get('LEAN_PATH', '')])
    order = json.loads(Path('module_order.json').read_bytes())
    if set(order) != {p.stem for p in root.glob('*.lean')} or order[-1] != 'PublicCheck':
        raise RuntimeError('Unexpected module list')
    for name in order:
        args = ['lean', '-o', str(out / (name + '.olean')), name + '.lean']
        run = subprocess.run(args, env=env, capture_output=True)
        (out / (name+'.json')).write_text(json.dumps({'argv':args,'exit':run.returncode}), encoding='utf8')
        (out / (name+'.stdout')).write_bytes(run.stdout)
        (out / (name+'.stderr')).write_bytes(run.stderr)
        run.check_returncode()
        if run.stderr or b'warning:' in run.stdout:
            raise RuntimeError('Review diagnostics in '+name)
        print(name, 'compiled', flush=True)
    review(run.stdout.decode('utf8'))
