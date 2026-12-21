#!/usr/bin/env bash
# No external Lean packages or network calls are required with Lean 4.19.0 installed.
set -euo pipefail
cd "$(dirname "$0")"
lake build
if grep -Enw 'sorry|admit|axiom|native_decide' Introselect.lean Introselect/*.lean; then
    echo 'Unexpected proof escape or unverified reduction.' >&2
    exit 1
fi
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import sys
expected={line.split()[-1] for line in Path('Audit.lean').read_text().splitlines() if line.startswith('#print axioms')}
actual=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    if 'depends on axioms:' in line:
        name,rest=line.split(' depends on axioms: ')
        actual.add(name.strip("'"))
        if set(rest.strip('[]').split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected axiom in '+line)
if actual!=expected or not expected:
    raise SystemExit('Incomplete axiom audit')
print('Audited',len(expected),'theorems.')
PY
