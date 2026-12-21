#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
if grep -Enw 'sorry|admit|axiom|native_decide|implemented_by' Introselect.lean Introselect/*.lean Palomar/Solution.lean; then
    echo 'Unexpected proof placeholder or unverified reduction.' >&2
    exit 1
fi
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
