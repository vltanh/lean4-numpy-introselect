# Repository guide

[Introselect.lean](../Introselect.lean) re-exports the proof library through [Median](../Introselect/Median.lean) and [Fallback](../Introselect/Fallback.lean). [Defs](../Introselect/Defs.lean) defines the counted kernel, input families, arithmetic guards and fallback certificate. The [Challenge](../Palomar/Challenge.lean) repeats these definitions and imports only Std. The [Solution](../Palomar/Solution.lean) imports the library.

## Proof dependencies

The [result map](results.md) gives the mathematical statements. This index groups the supporting lemmas by the step they establish. Names in the library belong to `Introselect`.

| Module | Declarations | Role |
| --- | --- | --- |
| [Kernel](../Introselect/Kernel.lean) | `right_le`, `scan_cap`, `work_cap` | Bound the right pointer, the fuelled scan and the sum of partition costs. |
| [Band](../Introselect/Band.lean) | `preparation`, `proceed`, `trade`, `finish`, `right_one`, `sweep`, `one_pass` | Follow the large entries through sentinel placement, successful tests, swaps and the final cut. |
| [Rotation](../Introselect/Rotation.lean) | `prefix_identity`, `prefix_lower`, `band_run`, `rotated_band`, `rotation_run`, `rotation_prefix`, `exact_rotation` | Realize the band invariant on increasing rotations and sum the counts. |
| [Segments](../Introselect/Segments.lean) | `left_span`, `right_span`, `cross`, `clear_cut` | Count uninterrupted scans and the pivot exchange when the pointers cross. |
| [Alternating](../Introselect/Alternating.lean) | `high_pass`, `low_pass`, `alternating_cost`, `least_reverse`, `suffix_edge`, `descending_quantile` | Show that the minimum scan starts a sequence of alternating high and low cuts. |
| [Median](../Introselect/Median.lean) | `flip_scan`, `flip_partition`, `descending_median`, `median_vs_quantile` | Recover the order on the left of the direct pivot and compare the two rank paths. |
| [Endgame](../Introselect/Endgame.lean) | `rim_pass`, `rim_run` | Iterate the three-key loss with a protected exceptional entry. |
| [Mirror](../Introselect/Mirror.lean) | `mirror_step`, `mirror_finish`, `mirror_scan` | Trace the exchange pairs in the third partition of a descending rotation. |
| [Entry](../Introselect/Entry.lean) | `first_pass`, `second_pass`, `first_two`, `entry_values`, `third_ready` | Determine the first cuts and prepare the input to the mirror scan. |
| [Descending](../Introselect/Descending.lean) | `third_pass`, `make_rim`, `descending_exact`, `decreasing_runway`, `descending_rotation`, `descending_formula` | Prove the guarded trace for a descending block and specialize it to a cyclic shift. |
| [Average](../Introselect/Average.lean) | `extra`, `total_mono`, `plan_of_good`, `median_cost_good`, `total_good`, `good_count`, `phase_lower`, `total_bound`, `phase_upper`, `room_for_budget`, `uniform_descending` | Sum over disjoint ranges of offsets, count their members and fit the logarithmic allowance. |
| [Fallback](../Introselect/Fallback.lean) | `run_upper`, `full_average`, `long_budget` | Induct over certified costs, transfer the phase bounds and evaluate the linear pass allowance. |

## Reading and reproduction

| Path | Contents |
| --- | --- |
| [paper/](paper/) | [Manuscript](paper/main.pdf), [TeX](paper/main.tex) and the [random-block plot](paper/blocks.pdf). |
| [figures/](figures/) | [Decreasing-input plot](figures/decreasing.svg) drawn from the archived counts. |
| [prior-work.md](prior-work.md) | Selection algorithms, implementation history, noise models and formal precedents. |
| [verification.md](verification.md) | Local builds, comparison checks and manual preflight settings. |
| [experiments/](../experiments/README.md) | Generic NumPy extracts, BSD notices, measurement harness, fixed seeds and CSV data. |
| [scripts/](../scripts/) | Axiom audit, consistency checks, plot renderer, proof replay and manuscript build. |
