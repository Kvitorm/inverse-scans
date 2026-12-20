"""Run both finite checks and compare the resulting JSON objects."""
from pathlib import Path
import tempfile, json, subprocess, sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
    for script, result in [('finite', 'finite'), ('check_one_step', 'certificates')]:
        new = Path(temp) / (result + '.json')
        cmd = [sys.executable, '-E', str(here / (script + '.py'))]
        if script == 'finite':
            with new.open('wb') as out:
                subprocess.run(cmd, check=True, stdout=out)
        else:
            subprocess.run(cmd + [str(new)], check=True)
        if json.loads(new.read_bytes()) != json.loads((here / new.name).read_bytes()):
            raise ValueError('Mismatch in ' + new.name)
        print('PASS', new.name, flush=True)
