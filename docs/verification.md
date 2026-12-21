# Verification

## Lean and Palomar

Run from the repository root on Linux with Elan, bubblewrap and Python 3.10 or later. Install PyYAML in the Python environment used for the checks. The [toolchain](../lean-toolchain) pins Lean `v4.37.1`. The [Lake manifest](../lake-manifest.json) has no external package dependencies.

```sh
python3 -m pip install PyYAML
bash scripts/check.sh
bash scripts/replay.sh
```

The [check script](../scripts/check.sh) builds the project, scans the proof sources for placeholders and unverified reductions, runs the audit and consistency checks, then invokes Comparator. The commands can also run separately.

| Command | Evidence |
| --- | --- |
| `lake build` | Compiles the library, [Challenge](../Palomar/Challenge.lean) and [Solution](../Palomar/Solution.lean). Only the standalone Challenge uses `sorry` for its comparison targets. |
| `lake env lean scripts/Audit.lean` | [Full imports](../scripts/Audit.lean) expose every proof, including auxiliary declarations. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. |
| `python3 scripts/check_sync.py` | Matches shared definitions, audit imports, comparison targets, metadata, manuscript labels and the result index. Recomputes the decreasing-input formulas and checks the chart against the data. |
| `lake env lake comparator --config=Palomar/comparator.json` | Checks the independent statements against the Solution with Lean and NanoDa. The Challenge imports only Std. |
| `bash scripts/replay.sh` | Exports the selected Solution declarations with `leanexport` into `.lake/replay/` and rechecks their dependencies using con-ron in verified mode. |

## Manuscript and data

With pdfLaTeX, AMS fonts and the standard recommended LaTeX packages, `bash scripts/paper.sh` produces `.lake/paper/main.pdf`. The script checks the final log for unresolved references, citation problems and overfull boxes. The [archived manuscript](paper/main.pdf) uses [main.tex](paper/main.tex) and the included [plot](paper/blocks.pdf).

The [experiment guide](../experiments/README.md) covers the pinned NumPy environment, the instrumented C++ kernels and the distinction between the depth-limited counts and complete calls. `python3 scripts/figure.py` writes the README figure to standard output. The archived timings depend on the machine and are excluded from the deterministic comparisons.

## Hosted preflight

| Field | Value |
| --- | --- |
| GitHub repository | [formal-audit/lean4-numpy-introselect](https://github.com/formal-audit/lean4-numpy-introselect) |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Formalization metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Statement and proof modules | `Palomar.Challenge` and `Palomar.Solution` |
| Workflow | [Palomar mechanical preflight](../.github/workflows/palomar-preflight.yml) |

The manual workflow calls the [pinned Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663) in full mode for the selected public commit. It requires the operator's actual authorization relationship. Check the commit, paths and `status` in the mechanical report. Local kernel checks and the [ordinary CI build](../.github/workflows/lean.yml) do not produce this report.
