# When is NumPy selection linear?

[Read the 25-page paper](paper/numpy_introselect_ams.pdf) · [LaTeX](paper/numpy_introselect_ams.tex) · [Lean results](Audit.lean) · [Experiments](experiments/README.md)

Two standard NumPy calls give the same median on decreasing data. Their comparison counts grow at different rates.

```python
import numpy as np
x = np.arange(2**20, dtype=np.float64)[::-1].copy()
assert np.median(x) == np.quantile(x, 0.5) == 524287.5
```

| Default call | Kernel comparisons on this input | Asymptotic count on decreasing input |
|---|---:|---:|
| `np.median(x)` | 2,097,154 | Θ(n) |
| `np.quantile(x, 0.5)` | 52,354,665 | Θ(n log n) |
| `np.percentile(x, 95)` | 49,181,258 | Θ(n log n) |

The quantile first selects the minimum. On this input that exchange makes the following pivots alternate between the second largest and the second smallest remaining keys. Each pass removes only two keys. With D = 2⌊log₂ n⌋, the minimum and the first D passes cost exactly n − 1 + D(n + 2 − D). The direct median immediately selects a central pivot.

## A random starting position still gives a superlinear average

Start with a decreasing array, shift it by a uniformly random offset, and compute the median. The expected cost is **Θ(n log n)**. At least n/2 − O(log n) shifts force this much work. This distribution has only n possible orders. A uniformly shuffled input gives a different distribution. With an increasing array the proof gives an Ω(n log log n) lower bound for uniform shifts.

The paper also analyzes independent Gumbel perturbations. It gives sharp worst-order bounds under total variation and both directions of relative entropy, and an adjacent-exchange construction. These results are separate from the decreasing-array example.

## What is proved

The target is the generic selection kernel on distinct keys, with scalable indices. The code comparisons include the actual searches and swaps in the ordinary pivot phase. The manuscript traces the paths taken on one-dimensional finite float64 arrays. We ran NumPy 2.3.5, checked versioned source for 2.5.4, and included the 1.24.2 generic index path for the sampling experiments. The statements exclude specialized single-rank SIMD paths. Correctness of the returned values is unaffected.

[NumPy's manual](https://numpy.org/doc/2.3/reference/generated/numpy.partition.html) lists a linear worst case for introselect. [Musser (1997)](https://webpages.charlotte.edu/rbunescu/courses/ou/cs4040/introsort.pdf) discussed the danger of a depth limit in selection, and [NumPy issue 22186](https://github.com/numpy/numpy/issues/22186) questioned the bound in 2022. We claim no priority for that warning. Sections 2–5 distinguish earlier work from the proposed separation and rotation results.

## Rebuild and check

The proof project uses Lean 4.19.0 with Std and no third-party Lean packages. From this directory, run

```sh
lake build
bash verify.sh
```

The second command builds the project and checks the dependencies of eleven named theorems against the standard Lean axiom set. The audit also needs Python 3. The proof sources contain no admitted steps.

| File | Main contribution |
|---|---|
| [Kernel](Introselect/Kernel.lean) | Counted median-of-three preparation, searches, exchanges and branch recursion |
| [Band](Introselect/Band.lean) and [Rotation](Introselect/Rotation.lean) | Exact loss and comparison formula for increasing rotations |
| [Segments](Introselect/Segments.lean) | Scan lemmas shared by the different input families |
| [Alternating](Introselect/Alternating.lean) | Minimum selection and the full alternating prefix on decreasing data |
| [Median](Introselect/Median.lean) | Direct median cost and the same-input separation for all n ≥ 4096 |
| [Entry](Introselect/Entry.lean), [Mirror](Introselect/Mirror.lean) and [Endgame](Introselect/Endgame.lean) | First three partitions and the recurring three-key loss for descending rotations |
| [Descending](Introselect/Descending.lean) | Exact trace law for arbitrary ordering of the larger suffix |
| [Average](Introselect/Average.lean) | Sum over all cyclic offsets, both parities and explicit finite bounds |
| [Fallback](Introselect/Fallback.lean) | Cost recurrence under stated group-size and shrinkage hypotheses, and a quadratic mean lower bound with a linear pass allowance |

**Scope of verification.** Lean models natural ranks and counts the ordinary phase up to the change of pivot policy. The separate fallback theorem assumes a cost recurrence. The C++ correspondence, dispatch, remaining requested ranks, derivation of the recurrence hypotheses, probability estimates for noisy weights and asymptotic refinements are argued in the paper. This project does not verify compiled NumPy or the entire manuscript in Lean.

For the paper, run `cd paper && tectonic -X compile numpy_introselect_ams.tex`. The figure is included. For numerical checks, follow the [reproduction guide](experiments/README.md). NumPy code extracts retain their upstream license notices.
