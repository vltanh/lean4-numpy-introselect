# Results and proof guide

[Manuscript](paper/main.pdf) · [Source](paper/main.tex) · [Challenge](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean) · [Experiments](../experiments/README.md)

## Comparison counts in Lean

An interval of length $n$ has last index $h=n-1$. Let $m=\lfloor h/2\rfloor$ and $D=2\lfloor\log_2 n\rfloor$. In the [model](../Introselect/Defs.lean), `work d a h k` counts at most $d$ ordinary partitions seeking zero-based rank $k$. It charges the comparisons in sample preparation and the inward scans. The final pivot exchange determines the next interval. Selection stops when the pivot hits the target, the interval has length at most two or the allowance runs out.

The library uses natural-number ranks and a function of the index. Only the active interval matters to a certified trace. The model omits the small-rank entry shortcut, the last pair, further rank requests and the fallback. The NumPy kernel can continue with ordinary pivots on a small residual after the cap. A **prefix** below ends at the model's stopping point. Counts of **complete calls** in the measurements include every requested rank and recursive call.

Each name in the following tables is a comparison target in `IntroselectChallenge`. The [Solution](../Palomar/Solution.lean) proves it using the same short name in `Introselect`. Source labels in [formalization.yaml](../Palomar/formalization.yaml) refer to the [TeX manuscript](paper/main.tex).

### Decreasing input

Theorem 4.1 starts from $n-1,n-2,\ldots,0$. The direct median's first pivot is $\lfloor n/2\rfloor$. At even lengths the lower median still needs a pass on the left. In the quantile path, `leastIndex` scans for the minimum, `suffix` exchanges it with the first key and discards position zero, and `quantilePrefix` charges $n-1$ for that scan. The suffix alternates between a high and a low pivot, losing two keys per pass.

| Target | Finite statement |
| --- | --- |
| [`descending_median`](../Introselect/Median.lean) | For $n\ge16$ the first median rank costs $n+2$ if $n$ is odd and $n+2+n/2+2$ if $n$ is even. |
| [`descending_quantile`](../Introselect/Alternating.lean) | For $2D+10\le n$ and $D+1\le k\le n-D-1$, the minimum and interpolation prefix cost $n-1+D(n+2-D)$, equation (5). The size and rank bounds imply $k\ge4$. |
| [`median_vs_quantile`](../Introselect/Median.lean) | At $k=m$ and $n\ge4096$, the direct prefix costs at most $2n$ and the quantile prefix at least $n\lfloor\log_2 n\rfloor$. |

The paper obtains the complete direct median count by accounting for the stored upper rank and final maximum scan. The full counts are $(3n+1)/2$ for odd $n$ and $2n+2$ for even $n$. The complete quantile cost includes the remaining work after the cap.

### Increasing rotations

For a right shift $r$ of $0,\ldots,h$, put

$$
P(r,d,h)=d(h+3)-\frac{d(d-1)(r+1)}{2}.
$$

The hypotheses are $1\le r$, $2r\le m$, $k\le m$ and $m+d(r+1)<h$. The kernel interpretation in Proposition 5.1 requires $k\ge3$ to avoid the small-rank shortcut. The ordinary-phase function itself has no such entry test.

| Target in [Rotation](../Introselect/Rotation.lean) | Finite statement |
| --- | --- |
| `rotation_run` | For any allowance at least $d$, the count includes `prefixCost r d h`. Equality holds at allowance $d$. |
| `rotation_prefix` | The count at allowance $d$ is $P(r,d,h)$, with the denominator cleared. |
| `exact_rotation` | At allowance $D$ the same identity holds when the fit inequality uses $d=D$. Taking $r=1$ gives $D(n+3-D)$ in equation (4). |

The [band invariant](../Introselect/Band.lean) permits any arrangement satisfying its pointwise inequalities. In particular the large head entries and the small body entries need no internal ordering. The code proves the cost under `Band` and constructs it for the rotation. The manuscript interprets the permutation families and sums a harmonic range of offsets.

### Decreasing rotations

For shift $r$, write $v=\lfloor r/2\rfloor$, $p=r-v$, $z=m-p-1$, $H=v-3$ and $b=\max(z,\lfloor H/2\rfloor)$. The [`Plan` inequalities](../Introselect/Defs.lean) in equations (6) and (7) require

$$
v\ge20,\quad p+1<m-2<p+v-5,\quad r\le h,\quad p<k,\quad k+3d+3\le r,
$$

$$
b+3d<H,\qquad
(2z+1+3d<H\ \lor\ \lfloor H/2\rfloor<z).
$$

Here the allowance is $d+3$. The input condition `Runway r h a` requires $r-1,\ldots,0$ at the front and values at least $r$ on the remaining interval. No ordering or injectivity of that suffix is needed in the proof.

| Target in [Descending](../Introselect/Descending.lean) | Finite statement |
| --- | --- |
| `descending_exact` | Under `Plan` and `Runway` the initial costs are $h+3,r+1,r-1$, followed by `prefixCost 2 d (v - 3)`. |
| `descending_rotation` | A right shift of $h,\ldots,0$ has this cost under `Plan` alone. |
| `descending_formula` | The cost under `Plan` and `Runway` equals $n+2+2r+dv-3d(d-1)/2$, equation (8). Lean clears the denominator. |

The local cuts are $r-1$, $1$ and $p-2$. In the retained interval, the exceptional key at $z$ and the ordered tail force one inner exchange. The next cut discards three keys. The last disjunction keeps the sampled middle away from $z$ throughout the recurrence.

### From shifts to means

Write $W_r(t)$ for `medianCost h t r` and $S(t)=\sum_{r=0}^h W_r(t)$. The uniform mean is $S(t)/n$. For $64(d+3)\le h$, an offset is certified by `good h d r` when

$$
m+3d+20\le r\le h-10,\qquad
r\le\lfloor 2h/3\rfloor-12\quad\text{or}\quad
r\ge\lfloor 2h/3\rfloor+3d+12,
$$

where the outer interval applies to both alternatives. Put $A=\max(0,m-6d-55)$ and $B=(d+3)\lfloor h/5\rfloor$.

| Target | Finite statement |
| --- | --- |
| [`plan_of_good`](../Introselect/Average.lean) | Every certified shift satisfies the entry and guard inequalities for $k=m$. |
| [`median_cost_good`](../Introselect/Average.lean) | Each such shift costs at least $B$. |
| [`good_count`](../Introselect/Average.lean) | The sum of the indicators of certified shifts is at least $A$. |
| [`phase_lower`](../Introselect/Average.lean) | $S(d+3)\ge AB$, summing over all offsets. |
| [`work_cap`](../Introselect/Kernel.lean) | For any input, target and allowance $t$, the count is at most $t(2h+4)$. |
| [`phase_upper`](../Introselect/Average.lean) | $S(t)\le n t(2n+2)$ for all $t$. |
| [`uniform_descending`](../Introselect/Average.lean) | For $n\ge4096$, $\lfloor n/3\rfloor D\lfloor n/6\rfloor\le S(D)\le nD(2n+2)$. |
| [`long_budget`](../Introselect/Fallback.lean) | For $n\ge4096$ and $t=\lfloor(n-1)/64\rfloor$, $S(t)\ge\lfloor n/3\rfloor t\lfloor n/6\rfloor$. |

### Conditional bounds for complete costs

[`Run U st n c`](../Introselect/Defs.lean) is an inductive certificate for cost $c$ on size $n$ at stage `st`. A terminal operation costs at most $Un$. A fresh call may spend at most $Un$ before switching on a residual of size at most $n$. A fallback split pays at most $Un$ locally, calls fresh selection on at most $n/5$ group medians and continues fallback on at most $3n/4$ keys.

| Target in [Fallback](../Introselect/Fallback.lean) | Finite statement |
| --- | --- |
| `run_upper` | A certified cost is at most $30Un$ for a fresh call and $29Un$ for fallback. The split estimate uses $1+30/5+29(3/4)\le29$. |
| `full_average` | For $n\ge4096$, assume $C_r\ge W_r(D)$ and `Run U .fresh n` for $C_r$ at every offset below $n$. Then $\lfloor n/3\rfloor D\lfloor n/6\rfloor\le\sum_r C_r\le n(30Un)$. |

The upper bound requires a common allowance $U$. The paper argues for $U=O(1+D)$ in the generic kernel and constant $U$ under cumulative work limits. Establishing the split hypotheses and connecting the C++ implementation to these certificates are outside the Lean development.

## Manuscript results by section

The table covers the numbered results of the [paper](paper/main.pdf). The links above identify the exact portions proved in Lean. The probability estimates and complete-call interpretations below are mathematical arguments in the manuscript.

| Result | Claim and scope |
| --- | --- |
| Theorem 1.1 | The worst expected cost over ordered weights under total variation, forward entropy and reverse entropy follows the scales below. |
| Theorem 1.2 | A bound on the weight ratio gives uniform linear cost across the first half of the ranks exactly for bounded ratio allowances. |
| Theorem 3.1 | The generic middle rank and the stated floating-point calls have worst-case cost $\Theta(n\log n)$. A right rotation by one witnesses the lower bound. One adjacent swap can suffice for the median. |
| Lemma 3.2 | If $S$ sums active lengths through the cap of a fresh call, the full cost is $O(n+S)$. This charging argument uses the actual fallback size estimate. |
| Theorem 4.1 | The [decreasing prefixes](#decreasing-input) give a linear direct median and a $\Theta(n\log n)$ default interpolated median on the same data. |
| Corollary 4.2 | Strictly increasing transformations preserve comparisons. Fixing the first and last $2D+4$ positions allows arbitrary interior permutations for the quantile lower bound at large $n$. |
| Proposition 5.1 | The [increasing trace](#increasing-rotations) gives a uniform-shift median lower bound of $\Omega(n\log\log n)$. Sharpness is open. |
| Theorem 5.2 | Uniform shifts of decreasing data give $\Theta(n\log n)$ mean median cost. At least $n/2-O(\log n)$ shifts force long scans. The complete median has $\liminf \mathbb E C/(nD)\ge3/16$. Fixed quantiles and percentiles with fraction $1/4<q<1$ have the same order. |
| Corollary 5.3 | Allowing at least $\lfloor(n-1)/64\rfloor$ ordinary passes while unresolved gives quadratic mean ordinary work. Lean treats the displayed allowance. |
| Theorem 6.1 | With independent uniform orders in separated blocks of sizes $b=n-m$ and $3\le m\le n/5$, exchanging positions $0,b$ changes the mean from $\Theta(n)$ to $\frac23 b\log m+O(n)$. The fluctuation scale is $b\sqrt{(10/27)\log m}$ with a normal limit. At $m=\lfloor n/5\rfloor$ the cost divided by $n\log n$ tends to $8/15$ in probability. A one-place right rotation gives the same conclusions. |
| Lemma 6.2 | With $r\ge2$ upper keys the surviving count $j$ has mass $2(r-1-j)/(r(r-1))$ on $0\le j\le r-2$. The retained orders are independent and uniform. |
| Lemma 6.3 | The uncapped pass count has mean $\frac23 H_m-\frac29$ for $m\ge3$, variance $\frac{10}{27}\log m+O(1)$ and a normal limit after standardization. |
| Corollary 6.4 | Weights $1,n^{-2}$ transfer the block means and swapped normal limit to independent Gumbel scores. |
| Lemma 7.1 | Conditional on the exposed history, active exponential keys remain independent with their original rates truncated to the same interval. |
| Lemma 8.1 | With $I$ inversions in the prescribed upper-key order, at least $\min(D,\max(0,\lfloor(m-I)/2\rfloor))$ passes retain every lower key. |
| Proposition 8.2 | With $m=O(\log n)$ exceptional rates $(\log n)^{-2}16^{-j}$, the unswapped layout has linear expected cost. As $m$ grows, the exchange forces at least $\min(D,\lfloor3m/8\rfloor)$ long passes with probability tending to one. Equations (10) and (11) bound the discrepancies. |
| Corollary 8.3 | At $m=3D$ the swapped cost reaches at least $(1-o(1))nD$ with high probability. Coupled winners agree almost surely. Their ordered law approaches uniform sampling without replacement in total variation for $k=o(n/\log n)$. |
| Lemma 9.1 | With $M$ normalized rates $np_i$ outside $[1/2,2]$, expected cost is $O(n(1+M))$. |
| Lemma 9.2 | For reverse entropy allowance $\epsilon$, expected cost is $O(n(1+\sqrt{n\epsilon}))$. |
| Lemma 9.3 | Under the stated sparsity condition, the joint probability of a moderate-rate pivot and a long next pass sampling at least two exceptional labels is $o((\log n)^{-2})$, uniformly in the exposed history. |
| Lemma 10.1 | A single upper key at position one, with the remaining upper keys at the tail and uniformly ordered lower keys, gives $O_\eta(n)$ expected cost for $m=O(\log n)$ and $3\le k\le(1-\eta)n$. |
| Theorem 10.2 | The discrepancy bounds extend to $3\le k\le(1-\eta)n$ for fixed $0<\eta<1$ and to the stated median and fixed interior quantile or percentile calls. Adjacent exchanges attain the lower orders. |

### Noise and weight scales

For positive weights $w_i$, let $p_i=w_i/\sum_j w_j$, $U_i=1/n$, $B=n\epsilon$ and $\ell=\log\log n$. Independent standard Gumbels $G_i$ give scores $-\log w_i-G_i$. Exponentiating preserves the order and gives independent exponential times. For $3\le k\le\lfloor n/2\rfloor$, Theorem 1.1 takes the supremum over all ordered probabilities within allowance $\epsilon$. Logarithms here are natural.

| Discrepancy at most $\epsilon$ | Worst expected comparisons up to constants | First full slowdown scale |
| --- | --- | --- |
| Total variation | $n(1+\min(B,\log n))$ | $(\log n)/n$ |
| $\mathrm{KL}(p\Vert U)$ | $n(1+\min(B,\log n))$ | $(\log n)/n$ |
| $\mathrm{KL}(U\Vert p)$ | $n(1+\min(B/\ell,\sqrt B,\log n))$ | $(\log n)^2/n$ |

For the ratio allowance $R\ge1$ put $Q=\min(R,n)$. Theorem 1.2 bounds the worst expectation between $cn(1+\log Q)$ and $C\min(n(1+\log n),n(1+\log R)+kR)$. These agree up to constants depending on $\eta$ for $k\le n^{1-\eta}$. Equation (9) gives a two-level construction reaching at least $(2/3-\gamma)n\log Q$ with probability tending to one for any fixed $\gamma>0$ as $Q\to\infty$.

## Numerical checks and implications

Section 11 reports [complete kernel counts and timings](../experiments/README.md). Section 12 gives the verification boundary. Section 13 analyzes a uniform shuffle for expected linear cost and a cumulative bound on scanned lengths with three-way fallback for worst-case linear cost. Neither change is part of the instrumented NumPy kernel. Open questions include sharp rotation constants, the increasing-shift mean, the $kR$ term for proportional ranks and analogous estimates for vectorized partition schemes.
