# Reproducing the NumPy experiments

Run these commands in the experiments directory. The paper and Lean project are linked from the [main README](../README.md).

## Reproduce the checks

The harness ran on 64-bit Linux, Python 3.12.16, NumPy 2.3.5, GCC 14.2.0 and Matplotlib 3.10.8. Use a C++17 compiler installed as g++. The programs build a temporary shared object and leave the installed NumPy unchanged. With dependencies already installed, all experiments can run offline. Use the pinned NumPy version for exact partition-layout tests.

```sh
python -m pip install -r requirements.txt
bash check.sh
```

The script checks six deterministic output files. The optional `bash check.sh --parallel` runs five of the experiments concurrently. The script checks the finite identities and compares every generated CSV against the archived copy. Small floating-point differences in means or standard errors may depend on platform and math libraries. Scripts that accept `--full` use fewer inputs when the flag is omitted.

## Experiments and data

- `python verify_decreasing.py` generates `decreasing.csv`. It checks 4,710 formula instances and 1,238 arbitrary interior permutations with seed 925. The quantile uses both interpolation neighbors even when the fractional part vanishes.
- `python verify_rotations.py --full` generates `rotations.csv`. It enumerates every shift at sizes 256 through 16,384 in powers of two and checks the exact pre-fallback formulas on additional lengths of either parity. A temporary second build stops the counter at the depth limit. The output CSV uses the complete kernel. Only this exact-prefix test uses the early-return copy. Seed 1597 controls permutations of the larger suffix.
- `python benchmark.py > new_timings.csv` measures the public NumPy functions, with seed 8012. The archived `benchmark.csv` records 31 trials after three warm-ups per case. We generated the arrays before timing and randomized the call order. These machine-dependent measurements are excluded from bytewise checks. The two decreasing-input methods in the paper use rows with shape `descending` and methods `median` and `quantile50`.
- `python plot.py` regenerates the block figure in the sibling paper directory. The original Figure 1 is included.

- `reproduce.py --full` generates `comparisons.csv` for Table 2 and Figure 1. Seed 777, seven sizes, 128 pairs per size. The script checks native value and index layouts, rotated arrays, and the full pass-count law by enumeration.
- `verify_thresholds.py --full` generates `thresholds.csv` for Table 3. Seed 27182, six sizes, 64 pairs per size. The exchange uses zero-based positions 0 and n−m. The file includes total variation, both KL divergences, standard errors and the number of runs meeting the full sufficient certificate. A missed certificate does not indicate a wrong result. This script checks the inversion bound, binary matching rule and stochastic comparison.
- `verify_neighbors.py --full` generates `neighbors.csv` for the adjacent-exchange experiment. Seed 40620, six sizes, 64 pairs per size. Top-three and median exchange 0 and 1. The 95th percentile exchanges 1 and 2 because of the initial minimum scan. Each pair carries the same noise with each record.
- `verify_range.py --full` generates `range.csv` for Table 4. Seed 1073, eight ratios, 128 pairs per ratio. Each ratio uses the same noise vectors. The last two columns give paired standard errors of differences.
- `verify_adjacent.py` checks 480 even and odd pairs in the deterministic and independent-interval examples, with seed 418. `verify_overlap.py` checks 645,120 labelled states of the mixed-class partition argument.
- `measure.cpp` contains the counter, signed 64-bit index types, pivot capacity 50, bit-index routine and entry points. The comparator counts native less-than operations on distinct finite doubles. It includes comparisons in recursive calls.

Tables report mean comparisons per input key, with raw deterministic counts also in `comparisons.csv`. Counts exclude score formation, copies and surrounding Python code. These are synthetic inputs. The geometric construction uses extremely small weights. It is generated on the log scale. The two-weight sweep examines more modest ratios. The asymptotic results assume scalable indices, continuous perturbations and exact comparisons. The finite checks supplement the mathematical arguments. The Lean project at the repository root covers the deterministic kernel model and the cyclic-shift bounds.

## Kernel provenance and scope

The contiguous upstream extracts `kernel-1.24.2.inc` and `kernel-2.3.5.inc` span the generic forward declaration through the end of the selection implementation. Each header records its upstream URL and Git blob identifier. The two corresponding NumPy BSD notices are included. The harness uses the generic 1.24.2 index path for the top-k application and the 2.3.5 multi-rank value path for the median and quantile calls. Native NumPy 2.3.5 checks compare complete layouts on selected fixtures. Single-rank SIMD dispatch is outside the claim. The paper identifies the later source version inspected separately.

The original NumPy extracts are unchanged. No change has been submitted to the NumPy project.
