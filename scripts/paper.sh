#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../docs/paper"
out=../../.lake/paper
mkdir -p "$out"
for pass in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" main.tex
done
if grep -E 'undefined references|undefined citations|Overfull|multiply defined|Rerun to get' "$out/main.log"; then
    exit 1
fi
