#!/usr/bin/env bash
# Run from any location. A fresh temporary directory keeps archived CSVs intact.
set -euo pipefail
cd "$(dirname "$0")"
scratch=${XDG_STATE_HOME:-$HOME/.local/state}/agent-scratch/numpy-introselect
mkdir -p "$scratch"
export TMPDIR="$scratch"
temporary=$(mktemp -d -p "$scratch")
echo "Comparison tables in $temporary"
python -c 'import numpy, sys; assert sys.flags.optimize == 0, "Unset PYTHONOPTIMIZE to enable checks"; assert numpy.__version__=="2.3.5", "Use NumPy 2.3.5 for the exact driver layout checks."'
python verify_overlap.py
python verify_adjacent.py
run_experiment() {
    python "$1" --full > "$temporary/$2"
    diff -u "$2" "$temporary/$2"
    echo "Verified $2"
}
python verify_decreasing.py > "$temporary/decreasing.csv"
diff -u decreasing.csv "$temporary/decreasing.csv"
echo "Verified decreasing.csv"
if [[ "${1-}" == "--parallel" ]]; then
    run_experiment reproduce.py comparisons.csv & one=$!
    run_experiment verify_thresholds.py thresholds.csv & two=$!
    run_experiment verify_neighbors.py neighbors.csv & three=$!
    run_experiment verify_range.py range.csv & four=$!
    run_experiment verify_rotations.py rotations.csv & five=$!
    status=0
    for job in "$one" "$two" "$three" "$four" "$five"; do
        wait "$job" || status=1
    done
    exit "$status"
else
    run_experiment reproduce.py comparisons.csv
    run_experiment verify_thresholds.py thresholds.csv
    run_experiment verify_neighbors.py neighbors.csv
    run_experiment verify_range.py range.csv
    run_experiment verify_rotations.py rotations.csv
fi
