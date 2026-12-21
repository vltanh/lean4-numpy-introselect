# Reproducing the NumPy experiments

[Results by section](../docs/results.md) · [Manuscript](../docs/paper/main.pdf) · [Lean verification](../docs/verification.md)

The [C++ counter](measure.cpp) counts calls to the strict comparison on distinct, finite binary64 scores. Counts include recursive selection and all requested ranks unless a test explicitly stops at the depth cap. Score formation, copying, averaging, index arithmetic and Python overhead are outside the counter.

## Run the checks

Use a C++17 compiler named `g++` and the [pinned Python packages](requirements.txt). The archived measurements use 64-bit Linux, Python 3.12.16, NumPy 2.3.5, GCC 14.2.0 and Matplotlib 3.10.8. From the repository root, run

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r experiments/requirements.txt
bash experiments/check.sh --parallel
```

Omit `--parallel` to reduce peak memory. The [runner](check.sh) prints its output directory and compares each deterministic table byte for byte with the archive. It compiles shared objects in a scratch directory and leaves the installed NumPy package untouched. Full partition layouts depend on the pinned version. Floating-point summaries may vary with the platform. Individual generators write CSV to standard output and diagnostics to standard error. Omitting `--full` where supported selects a smaller run.

## Comparison tables

| Data | Generator | What to look for |
| --- | --- | --- |
| [decreasing.csv](decreasing.csv) | [verify_decreasing.py](verify_decreasing.py) | Table 1. Complete median and interpolated counts alongside the minimum and sampled prefix. Seed 925 permutes the interior while preserving the extreme keys. |
| [rotations.csv](rotations.csv) | [verify_rotations.py](verify_rotations.py) `--full` | Table 1. Exhaustive right shifts at powers of two from 256 through 16,384. The CSV gives full costs per key. An instrumented variant separately checks exact prefixes, both parities and arbitrary higher-valued suffix orders with seed 1597. |
| [comparisons.csv](comparisons.csv) | [reproduce.py](reproduce.py) `--full` | Table 2 and Figure 1. Native value and index layouts, one-place rotations, the pass-count law and paired random blocks with seed 777. |
| [thresholds.csv](thresholds.csv) | [verify_thresholds.py](verify_thresholds.py) `--full` | Table 3. Exchange positions $0,n-m$ under geometric weights. Seed 27182. Includes total variation, both entropy directions, standard errors and sufficient certificates. |
| [neighbors.csv](neighbors.csv) | [verify_neighbors.py](verify_neighbors.py) `--full` | Section 11. Exchange adjacent positions $0,1$ for top-three selection and the median, or $1,2$ for the percentile because the minimum scan comes first. Each record keeps its noise, with seed 40620. |
| [range.csv](range.csv) | [verify_range.py](verify_range.py) `--full` | Table 4. Weight ratios at fixed length with shared noise across rows. The final columns are standard errors of paired differences. Seed 1073. |

[verify_adjacent.py](verify_adjacent.py) checks the deterministic and independent-interval examples at even and odd lengths with seed 418. [verify_overlap.py](verify_overlap.py) exhausts labelled mixed-class states. The threshold generator checks the inversion bound, binary scan matching and stochastic rank inequality. A sufficient certificate can fail even when the measured cost exceeds the lower bound.

## Figures and timings

Run `python experiments/plot.py` from the root to draw the [random-block figure](../docs/paper/blocks.pdf) into `.lake/figures/blocks.pdf`. The [README figure](../docs/figures/decreasing.svg) comes from `python scripts/figure.py`.

[benchmark.py](benchmark.py) measures unmodified public calls on arrays prepared before timing. It randomizes call order with seed 8012. The [archived timings](benchmark.csv) are machine dependent and excluded from bytewise checks. To record a fresh run, redirect its output to a new file. The decreasing comparison uses shape `descending` and methods `median` and `quantile50`.

## Kernel provenance

The generic [1.24.2 index path](kernel-1.24.2.inc) and [2.3.5 value path](kernel-2.3.5.inc) are contiguous extracts. Their headers give the versioned source URLs and Git blob identifiers. The [1.24.2](LICENSE-numpy-1.24.2.txt) and [2.3.5](LICENSE-numpy-2.3.5.txt) NumPy BSD notices apply. The harness supplies signed 64-bit indices, a pivot stack of capacity 50 and the bit-index routine. Specialized single-rank SIMD dispatch is outside the experiment.

The geometric family uses very small synthetic weights and forms scores on the log scale. The ratio sweep probes more moderate weights. The asymptotic analysis assumes scalable indices, continuous perturbations and exact comparisons.
