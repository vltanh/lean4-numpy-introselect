# When is NumPy selection linear? Medians, quantiles and random cyclic shifts in Lean 4

[![Lean Action CI](https://github.com/formal-audit/lean4-numpy-introselect/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/formal-audit/lean4-numpy-introselect/actions/workflows/lean.yml?query=branch%3Amain)

On decreasing data, `np.median(x)` and `np.quantile(x, 0.5)` return the same middle value. The generic NumPy kernel uses $\Theta(n)$ comparisons for the direct median and $\Theta(n\log n)$ for the interpolated quantile. The difference begins with the quantile's request for the minimum. Moving it to the front changes which keys the next partition samples.

```python
import numpy as np

x = np.arange(2**20, dtype=np.float64)[::-1].copy()
assert np.median(x) == np.quantile(x, 0.5) == 524287.5
```

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/main.tex) · [Results by section](docs/results.md) · [Reproduction guide](experiments/README.md)

![Comparisons per key on decreasing arrays. The direct median stays near two. At length 2²⁰ the quantile reaches 49.93, including 41.00 through the depth limit.](docs/figures/decreasing.svg)

*At $2^{20}$ keys, the [instrumented NumPy 2.3.5 kernel](experiments/decreasing.csv) used 2,097,154 comparisons for the median and 52,354,665 for the quantile. The dashed line counts the minimum scan and sampled partitions through the depth limit. They account for 42,990,095 of the quantile comparisons.*

## Definitions

The [selection model](Introselect/Defs.lean) uses distinct ranks from zero through $h=n-1$. A pass samples the first, lower middle and last positions, moves the pivot and sentinels into place, then scans inward. The cut determines which side survives. The ordinary phase has allowance

$$
D=2\lfloor\log_2 n\rfloor.
$$

The function `work` counts key comparisons for a single target through this cap. The median targets $m=\lfloor h/2\rfloor$. The default quantile at 0.5 first pays $n-1$ comparisons for the minimum, then seeks rank $m-1$ in the remaining suffix. Its prefix costs exactly $n-1+D(n+2-D)$ under the [rank and length conditions](docs/results.md#decreasing-input).

## Results

The standalone [Challenge](Palomar/Challenge.lean) states the finite bounds. The [Solution](Palomar/Solution.lean) proves them from [Introselect](Introselect.lean). The [result map](docs/results.md) gives the hypotheses, constants and correspondence to the paper.

| Declaration | Result |
| --- | --- |
| `descending_median`, `descending_quantile` | Exact counts for the first median rank and the quantile prefix, for both parities. |
| `median_vs_quantile` | For $n\ge4096$ the direct prefix costs at most $2n$ and the quantile prefix at least $n\lfloor\log_2 n\rfloor$. |
| `rotation_run`, `rotation_prefix`, `exact_rotation` | For increasing ranks shifted right by $r>0$ with $2r\le\lfloor h/2\rfloor$ and target $k\le\lfloor h/2\rfloor$, the fit condition $\lfloor h/2\rfloor+d(r+1)<h$ ensures that each of the first $d$ passes discards $r+1$ keys. Their comparison counts form an arithmetic progression. |
| `descending_exact`, `descending_rotation`, `descending_formula` | Exact cost for a decreasing block of the smallest ranks followed by any larger suffix. This includes decreasing rotations. |
| `plan_of_good`, `median_cost_good`, `good_count` | Explicit intervals certify expensive median calls for at least $n/2-O(D)$ offsets. |
| `phase_lower`, `work_cap`, `phase_upper` | Lower and upper sums over cyclic shifts and a pointwise bound for arbitrary inputs. |
| `uniform_descending` | A uniformly shifted decreasing array has mean ordinary median cost $\Theta(n\log n)$ under the logarithmic allowance. |
| `long_budget` | The mean has a quadratic lower bound at allowance $\lfloor(n-1)/64\rfloor$. The general cap supplies the matching order. |
| `run_upper`, `full_average` | Conditional bounds for costs satisfying a fallback recurrence. The average also requires domination of the ordinary prefix. |

The [manuscript results](docs/results.md#manuscript-results-by-section) include the complete public-call analysis, an $\Omega(n\log\log n)$ mean lower bound for increasing rotations, a normal limit after exchanging records in random blocks, and [sharp distance bounds](docs/results.md#noise-and-weight-scales) for independent Gumbel perturbations. These arguments, the C++ correspondence, dispatch and the derivation of fallback hypotheses lie outside the Lean proofs. The public-call analysis concerns the generic kernel with scalable indices and distinct finite keys. Single-rank SIMD implementations are outside its scope.

## Proof outline

On decreasing input the direct pivot lands at $\lfloor n/2\rfloor$. It resolves the odd median immediately. For even lengths, a further pass leaves the lower median alone. The quantile's minimum exchange instead produces a suffix whose pivots alternate between the second largest and second smallest remaining keys. Each pass discards only two keys.

For a decreasing right shift by $r$, the smallest $r$ keys come first in decreasing order. Under the [entry and guard inequalities](docs/results.md#decreasing-rotations), the first cuts leave an exceptional key and an ordered tail. Each subsequent pass discards three keys. Summing over the certified shifts and bounding all shifts above gives, for $n\ge4096$,

$$
\lfloor n/3\rfloor D\lfloor n/6\rfloor
\le \sum_{r=0}^{n-1}W_r(D)
\le nD(2n+2).
$$

Here $W_r(D)$ is the ordinary median cost. Dividing by $n$ averages over starting positions. A uniform shuffle has a different distribution.

| Proof step | Lean source |
| --- | --- |
| Bound the inward scans and follow the cut | [Kernel](Introselect/Kernel.lean), [Segments](Introselect/Segments.lean) |
| Track large entries and sum the decreasing pass lengths | [Band](Introselect/Band.lean), [Rotation](Introselect/Rotation.lean) |
| Compare the direct path and the preliminary minimum | [Median](Introselect/Median.lean), [Alternating](Introselect/Alternating.lean) |
| Follow the initial cuts and the recurring three-key loss | [Entry](Introselect/Entry.lean), [Mirror](Introselect/Mirror.lean), [Endgame](Introselect/Endgame.lean), [Descending](Introselect/Descending.lean) |
| Sum over offsets and bound certified complete costs | [Average](Introselect/Average.lean), [Fallback](Introselect/Fallback.lean) |

## Prior work

[Musser (1997)](https://webpages.charlotte.edu/rbunescu/courses/ou/cs4040/introsort.pdf#page=9) explained why a logarithmic depth cap can permit superlinear selection work. [NumPy issue 22186](https://github.com/numpy/numpy/issues/22186) questioned the [documented linear bound](https://numpy.org/doc/2.3/reference/generated/numpy.partition.html) in 2022. [Lilly](https://raw.githubusercontent.com/brucelilly/quickselect/19e0a292197ea25f311d9ba7aa4681142cc08f9a/lib/libmedian/doc/pub/generic/paper.pdf#page=14) traced how endpoint sampling can sustain bad rotations. Here the exact NumPy exchanges explain the separation on the same input and the mean over all cyclic offsets. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean `v4.37.1` supplies Std, Comparator and the independent kernels. Run from the repository root with Python 3.10 or later, PyYAML and bubblewrap. The [verification guide](docs/verification.md) explains each check and the optional manuscript and experiment builds.

```sh
bash scripts/check.sh
bash scripts/replay.sh
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml) · [Axiom audit](scripts/Audit.lean)

## Layout

```text
Introselect/   counted kernel, trace invariants, averages and fallback recurrence
Palomar/       Challenge, Solution, Comparator configuration and metadata
docs/          manuscript, figures, results, prior work and verification guide
scripts/       Lean audit, consistency checks, kernel replay and paper build
experiments/   NumPy extracts, instrumentation, checks and archived data
```

[Library entry point](Introselect.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits and provenance](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE). NumPy extracts retain their [1.24.2](experiments/LICENSE-numpy-1.24.2.txt) and [2.3.5](experiments/LICENSE-numpy-2.3.5.txt) BSD notices.
