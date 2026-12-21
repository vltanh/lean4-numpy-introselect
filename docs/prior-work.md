# Prior work on selection costs

The distinction that matters for NumPy is **when** the fallback starts. A deterministic selector can finish a remaining interval in linear time even if the preceding partitions have already used order $n\log n$ comparisons. The [manuscript](paper/main.pdf) identifies public calls and input families for which the preceding work alone reaches that scale. The [Lean results](results.md#comparison-counts-in-lean) give finite bounds for the sampled phase.

## The NumPy question

The [NumPy 1.8 release notes](https://numpy.org/doc/stable/release/1.8.0-notes.html) introduced partition-based selection for order statistics. The [2.3 partition manual](https://numpy.org/doc/2.3/reference/generated/numpy.partition.html) lists a linear worst case for introselect. In August 2022, bpleshakov proposed $O(n\log n)$ in [issue 22186](https://github.com/numpy/numpy/issues/22186). The discussion of [Kaushik-Iyer's documentation patch](https://github.com/numpy/numpy/pull/22202) raised the median-of-medians guard as a reason to expect linear time. The depth-limit objection therefore predates the analysis of these public calls.

In [NumPy 2.3.5](https://github.com/numpy/numpy/blob/v2.3.5/numpy/_core/src/npysort/selection.cpp#L381-L434), the allowance is twice the index of the leading bit of the original length. A long pass costs one unit of this allowance even if it discards only two keys. The fallback groups the interior into fives and makes a [fresh recursive selection](https://github.com/numpy/numpy/blob/v2.3.5/numpy/_core/src/npysort/selection.cpp#L259-L277). Its work and the prefix need separate estimates. The [2.5.4 selection source](https://github.com/numpy/numpy/blob/v2.5.4/numpy/_core/src/npysort/selection.cpp) has the same Git blob, `1a479178c9b5059618267c9b3e551e8674ac7946`.

| Call or experiment | Which order reaches selection |
| --- | --- |
| [Median](https://github.com/numpy/numpy/blob/v2.3.5/numpy/lib/_function_base_impl.py#L4034-L4054) | On finite binary64 data the first target is the lower middle rank. The maximum request for NaN handling makes this a multi-rank call even at odd lengths. |
| [Interpolated quantile](https://github.com/numpy/numpy/blob/v2.3.5/numpy/lib/_function_base_impl.py#L4854-L4866) | The extremes join the interpolation neighbors. The [driver](https://github.com/numpy/numpy/blob/v2.3.5/numpy/_core/src/multiarray/item_selection.c#L1304-L1312) processes sorted ranks. The minimum exchange changes the suffix before the middle rank is sought. |
| [Index selection](https://github.com/numpy/numpy/blob/v1.24.2/numpy/core/src/npysort/selection.cpp) | The sampling experiments use the generic 1.24.2 index implementation. In 2.3.5, a [single requested rank](https://github.com/numpy/numpy/blob/v2.3.5/numpy/_core/src/npysort/selection.cpp#L455-L476) can take a specialized SIMD path. |

The slowdown reported in [NumPy issue 32187](https://github.com/numpy/numpy/issues/32187) concerns dense lists of requested quantiles. Here a fixed list suffices. The difference already appears while finding one interpolation neighbor.

## What guarantees linear selection?

| Source | Guarantee and relevance |
| --- | --- |
| [Hoare, Algorithms 63–65 (1961)](https://courses.cs.vt.edu/~cs3114/Summer17/Notes/Supplemental/p321-hoare.pdf) | FIND restricts the next search to the side containing the target. The sum of active lengths determines the cost of repeated scans. |
| [Blum, Floyd, Pratt, Rivest and Tarjan (1973)](https://people.csail.mit.edu/rivest/pubs/BFPRT73.pdf) | PICK supplies a deterministic worst-case linear comparison bound. A bound on the cost of a stand-alone algorithm does not pay for earlier sampled passes. |
| [Floyd and Rivest (1975)](https://people.csail.mit.edu/rivest/pubs/FR75a.pdf) and [Kiwiel (2004)](https://arxiv.org/abs/cs/0402005) | Sampling can give small expected comparison counts. Kiwiel treats refined randomized variants, including nondistinct keys. |
| [Kirschenhofer, Prodinger and Martínez (1997)](https://www.cs.upc.edu/~conrado/research/papers/rsa-kpm97.pdf) and [Martínez and Roura (2001)](https://www.cs.upc.edu/~conrado/research/papers/sicomp-mr01.pdf) | Average counts for median-of-three FIND and analyses of sample size rely on the distribution of sampled ranks. A random cyclic offset makes each position uniform while preserving dependencies among the positions. |
| [Musser (1997), p. 9 of the preprint](https://webpages.charlotte.edu/rbunescu/courses/ou/cs4040/introsort.pdf#page=9) | Musser explicitly identified the $n\log n$ risk of a logarithmic depth limit and proposed tracking shrinkage or accumulated partition lengths. The manuscript's cumulative-work remedy uses this principle. |
| [Valois (2000)](https://dblp.org/rec/journals/spe/Valois00), [Alexandrescu (2017)](https://doi.org/10.4230/LIPIcs.SEA.2017.24) and [Rust's selector](https://doc.rust-lang.org/src/core/slice/sort/select.rs.html#73-95) | Progress detection, practical deterministic selection and a fixed pass allowance provide different ways to control bad runs. Rust's source explicitly explains the choice of a constant limit. |

## Structured orders and perturbations

[Bentley and McIlroy (1993)](https://gallium.inria.fr/~maranget/X/421/09/bentley93engineering.pdf) used structured input families and comparison counts to test sorting code. [Kiwiel (2003), §6.2](https://arxiv.org/pdf/cs/0312054#page=18) credits Valois for the test families and includes a sorted sequence rotated left once. [Lilly (2018)](https://cs.stackexchange.com/a/92070) shows how one-place rotations can repeatedly defeat first, middle and last sampling. In [*Sorting and selection without tears*, Figures 5 and 6 (2020)](https://raw.githubusercontent.com/brucelilly/quickselect/19e0a292197ea25f311d9ba7aa4681142cc08f9a/lib/libmedian/doc/pub/generic/paper.pdf#page=14), Lilly traces how Bentley and McIlroy’s partition can turn decreasing data into rotated children and studies the spacing of the samples. A rearrangement that makes the same first cut can leave a different next pivot.

The increasing trace here loses $r+1$ keys per pass for a range of right shifts $r$. The decreasing trace makes initial cuts at local ranks $r-1$, $1$ and $\lceil r/2\rceil-2$, then loses three keys per pass. A lower bound for **one** shift alone would contribute too little to the mean. The two intervals in [`good`](../Introselect/Defs.lean) give a set of expensive shifts of density at least $1/2-o(1)$. On unshifted decreasing data the slow path instead comes from choosing the minimum first.

[Fouz, Kufleitner, Manthey and Zeini Jahromi (2012)](https://arxiv.org/abs/0904.3898) study Hoare's Find under additive noise and partial permutations, including median-of-three sampling. Their lower bounds already show why perturbation alone need not give a uniform linear estimate. The manuscript varies the rates of independent exponential keys in fixed positions. It constrains the normalized **weights** by total variation or relative entropy. The distance between distributions on complete rank permutations is a different quantity.

In the random-block example a sampled lower key forces the pivot to be the smaller of the sampled upper keys. This gives the transition in Lemma 6.2. The normal limit in Lemma 6.3 uses the generating function of the pass count, an instance of the analytic method studied by [Hwang (1998)](https://doi.org/10.1006/eujc.1997.0179).

## Weighted sampling and the cost of finding winners

[Efraimidis and Spirakis (2006)](https://doi.org/10.1016/j.ipl.2005.11.003) assign random keys to weighted records. Taking a negative logarithm turns a power key $U_i^{1/w_i}$ into an exponential waiting time of rate $w_i$. [Maddison (2016)](https://arxiv.org/abs/1602.05986) relates exponential races to perturbation methods. [Kool, van Hoof and Welling (2019)](https://proceedings.mlr.press/v97/kool19a.html) develop Gumbel top-$k$ sampling without replacement.

[Xie, Santurkar, Ma and Liang (2023)](https://arxiv.org/abs/2302.03169) describe the selection step of data selection via importance resampling as linear time. Their [implementation](https://github.com/p-lambda/dsir/blob/4802a1c71cdb1ae3c8367e20df64fe14da6d597d/data_selection/base.py#L230-L243) partitions the negated perturbed scores at rank $k$ and takes the first $k$ indices. Moving each record together with its noise preserves the winners almost surely. It can change the sampled pivots. The manuscript quantifies this effect for synthetic weights, including an adjacent exchange. It makes no timing prediction for the training corpora.

## Formal precedents

| Development | What its theorems cover | Relationship to this project |
| --- | --- | --- |
| [Filliâtre, *Formal proof of a program: Find* (2007)](https://doi.org/10.1016/j.scico.2006.10.002) | Coq proof of correctness and termination of Hoare's imperative program | Here the model returns a comparison count. It does not specify the final selected value. |
| [Eberl, *The Median-of-Medians Selection Algorithm* (2017)](https://isa-afp.org/entries/Median_Of_Medians_Selection.html) | Executable Isabelle/HOL selector and recursive size bounds | Here the size bounds for the fallback are hypotheses of `Run`. |
| [CLRS-Lean, §9.3](https://tanktechnology.github.io/CLRS-Lean/CLRSLean/FourthEdition/Chapter_09/Section_09_3_Selection_In_Worst_Case_Linear_Time/) | Correctness and a $100n$ bound in its comparison-cost model for a functional recursive median-of-medians selector | The deterministic selector runs its grouping rule recursively. NumPy can restart sampled selection on the medians. |
| CSLib Frontier, [correctness](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/Query/Select/Correctness.html) and [cost](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/Query/Select/Cost.html) | The Lean query model proves rank correctness and at most $32n$ comparisons for deterministic selection with three-way partitioning. | The NumPy model follows the exact two-way exchanges and counts key comparisons up to a pass limit. |
| [CSLib Frontier, word RAM Quickselect](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/WordRAM/Quickselect.html) | In-place randomized selection with an expected linear time bound | The expectation here averages over the initial cyclic offset. Every pivot position is deterministic given the active interval. |

These developments are independent. The Lean project imports Std and uses none of their proofs.

## Search scope

The search on 21 December 2026 covered the manuscript's references, publisher records, arXiv full text, NumPy source and issue discussions, GitHub code, the Archive of Formal Proofs, CSLib, CLRS-Lean, the [Lean Zulip archive](https://leanprover-community.github.io/archive/stream/217875-Is-there-code-for-X%3F/topic/n.20smallest.20elements.20of.20array.html) and indexed [Palomar](https://palomar-registry.org/) entries. Searches combined *introselect*, *Quickselect*, *Hoare's Find* and *median of three* with *depth limit*, *cyclic shifts*, *rotated inputs*, *decreasing quantiles*, *one swap*, *smoothed analysis*, *Gumbel* and *formal verification*. The search located earlier warnings about depth and examples of bad rotations. It did not locate a prior formalization of the decreasing median and quantile separation or the uniform rotation bounds for this kernel. Index coverage and unpublished work limit that conclusion.
