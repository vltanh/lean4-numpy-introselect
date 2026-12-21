#!/usr/bin/env bash
# Check the declarations selected by Comparator with the bundled con-ron kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Palomar.Solution
mkdir -p .lake/replay
output=$(mktemp -p .lake/replay solution.XXXXXXXX.ndjson)
mapfile -t targets < <(python3 -c '
import json
from pathlib import Path
cfg = json.loads(Path("Palomar/comparator.json").read_text())
for name in cfg["theorem_names"] + cfg["definition_names"]:
    print(name)
')
(( ${#targets[@]} > 0 ))
lake env leanexport Palomar.Solution -- "${targets[@]}" > "$output"
lake env con-ron "$output"
