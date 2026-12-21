module

public import Std

/-!
# Comparison counts for NumPy's generic selection rule

Ranks and offsets start at zero. The last active index is h. The function
`work d a h k` counts key comparisons in at most d sampled partitions for
rank k. It stops at the cut, a residual of length at most two or exhausted
depth. It omits dispatch, later requested ranks and the fallback.

On decreasing data the minimum exchange in the quantile path leads to
alternating high and low pivots. The direct median reaches a central pivot.
For right shifts, `Plan` gives sufficient arithmetic conditions for the
descending trace. The sum `total f n` runs over offsets below n, so dividing
by n gives a uniform mean. Bounds on complete costs require both the
`Run` recurrence and domination of the counted prefix.
-/

@[expose] public section

namespace Introselect

abbrev Keys := Nat → Nat

def exchange (a : Keys) (i j : Nat) : Keys :=
  fun t => if t = i then a j else if t = j then a i else a t

/-- The three comparisons and sentinel exchange in `median3_swap_`. -/
def prepare (a : Keys) (h : Nat) : Keys :=
  let m := h / 2
  let x := if a h < a m then exchange a h m else a
  let y := if x h < x 0 then exchange x h 0 else x
  let z := if y 0 < y m then exchange y 0 m else y
  exchange z m 1

/-- Scan right to left from j-1. Fuel is the number of available positions. -/
def fromRight (a : Keys) (p : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if p < a j then fromRight a p j else j

structure Result where
  cut : Nat
  keys : Keys
  tests : Nat

def Result.charge (z : Result) (t : Nat) : Result := { z with tests := z.tests + t }

/-- The left pointer next reads i and the right pointer next reads j-1.
Advance the left pointer at each recursive call, including after a swap.
Fuel makes the function total even on inputs without sentinels.
Each left test costs 1, each right scan from j-1 through q costs j-q. -/
def scan (p : Nat) : Nat → Keys → Nat → Nat → Result
  | 0, a, _, _ => ⟨0, a, 0⟩
  | fuel + 1, a, i, j =>
    if a i < p then (scan p fuel a (i + 1) j).charge 1
    else
      let q := fromRight a p j
      if q < i then ⟨q, exchange a 0 q, 1 + (j - q)⟩
      else (scan p fuel (exchange a i q) (i + 1) q).charge (1 + (j - q))

def partition (a : Keys) (h : Nat) : Result :=
  let z := prepare a h
  (scan (z 0) (h + 1) z 2 h).charge 3

/-- The ordinary phase. The last one or two keys and the fallback are free
in this lower-bound model. The min guard is redundant on valid cuts. -/
def work : Nat → Keys → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | d + 1, a, h, k =>
    if h < 2 then 0 else
    let z := partition a h
    z.tests + if z.cut = k then 0
      else if k < z.cut then work d z.keys (min h (z.cut - 1)) k
      else work d (fun i => z.keys (i + z.cut + 1)) (h - z.cut - 1) (k - z.cut - 1)

/-- Cost of d ordinary passes with fixed loss r+1, inclusive high index h. -/
def prefixCost (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, h => h + 3 + prefixCost r d (h - r - 1)

/-- Right rotation of ranks 0,...,h by r places, for r ≤ h. -/
def rotated (h r : Nat) : Keys :=
  fun i => if i < r then h + 1 - r + i else i - r

/-- The full allowance of the generic NumPy kernel. -/
def budget (n : Nat) : Nat := 2 * n.log2

/-- Scan for the minimum exactly as in the rank-zero shortcut. -/
def leastIndex (a : Keys) : Nat → Nat
  | 0 => 0
  | h + 1 =>
    let i := leastIndex a h
    if a (h + 1) < a i then h + 1 else i

def reverseRanks (n : Nat) : Keys := fun i => n - 1 - i

def suffix (a : Keys) (n : Nat) : Keys :=
  fun t => exchange a 0 (leastIndex a (n - 1)) (t + 1)

/-- Count the preliminary minimum and the ordinary phase of the interpolation
rank. The integer k is the first interpolation rank in the original array. -/
def quantilePrefix (n k : Nat) (a : Keys) :=
  n - 1 + work (budget n) (suffix a n) (n - 2) (k - 1)

/-- Cost of the first median rank in the ordinary phase. -/
def medianPrefix (n : Nat) (a : Keys) := work (budget n) a (n - 1) ((n - 1) / 2)

structure Limits (p v e : Nat) : Prop where
  size : 20 ≤ v
  half : v ≤ p
  odd : p ≤ v + 1
  el : p + 1 < e
  er : e < p + v - 5

/-- A descending block of the r smallest ranks. The order of the rest is free. -/
structure Runway (r h : Nat) (a : Keys) : Prop where
  initial : ∀ t, t < r → a t = r - 1 - t
  rest : ∀ t, r ≤ t → t ≤ h → r ≤ a t

/-- Entry and guard inequalities for a descending block of length p + v,
followed by d passes after the initial cuts. -/
structure Plan (p v h k d : Nat) : Prop where
  lim : Limits p v (h / 2 - 2)
  length : p + v ≤ h
  above : p < k
  below : k + 3 * d + 3 ≤ p + v
  space : max (h / 2 - p - 1) ((v - 3) / 2) + 3 * d < v - 3
  safe : 2 * (h / 2 - p - 1) + 1 + 3 * d < v - 3 ∨ (v - 3) / 2 < h / 2 - p - 1

/-- A right cyclic shift of the strictly descending ranks h,...,0. -/
def decreasing (h r : Nat) : Keys :=
  fun t => if t < r then r - 1 - t else h - (t - r)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

/-- A uniform phase means a uniform right shift r from 0 through h. -/
def medianCost (h D r : Nat) := work D (decreasing h r) h (h / 2)

def good (h d r : Nat) : Prop :=
  h / 2 + 3 * d + 20 ≤ r ∧ r ≤ h - 10 ∧
  (r ≤ 2 * h / 3 - 12 ∨ 2 * h / 3 + 3 * d + 12 ≤ r)

instance (h d r : Nat) : Decidable (good h d r) := by unfold good; infer_instance

inductive Stage where
  | fresh
  | fallback

/-- A cost certificate. Each split pays for local work, a fresh pivot call
on group medians and a fallback call on the retained side. -/
inductive Run (U : Nat) : Stage → Nat → Nat → Prop where
  | done {st n c} (localBound : c ≤ U * n) : Run U st n c
  | switch {n m warm rest} (smaller : m ≤ n) (cost : warm ≤ U * n)
      (stopper : Run U .fallback m rest) : Run U .fresh n (warm + rest)
  | split {n groups retained own find recur}
      (blocks : 5 * groups ≤ n) (progress : 4 * retained ≤ 3 * n) (localBound : own ≤ U * n)
      (pivot : Run U .fresh groups find) (next : Run U .fallback retained recur) :
      Run U .fallback n (own + find + recur)

def coefficient : Stage → Nat
  | .fresh => 30
  | .fallback => 29

end Introselect

open Introselect

namespace IntroselectChallenge

theorem descending_median (n : Nat) (size : 16 ≤ n) :
    medianPrefix n (reverseRanks n) =
      n + 2 + (if n % 2 = 0 then n / 2 + 2 else 0) := by sorry

theorem descending_quantile (n k : Nat) (size : 4 * n.log2 + 10 ≤ n)
    (lo : budget n + 1 ≤ k) (hi : k + budget n + 1 ≤ n) :
    quantilePrefix n k (reverseRanks n) = n - 1 + budget n * (n + 2 - budget n) := by sorry

theorem median_vs_quantile (n : Nat) (size : 4096 ≤ n) :
    medianPrefix n (reverseRanks n) ≤ 2 * n ∧
    n * n.log2 ≤ quantilePrefix n ((n - 1) / 2) (reverseRanks n) := by sorry

theorem rotation_run {r h k d D : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (hd : d ≤ D) (fit : h / 2 + d * (r + 1) < h) :
    prefixCost r d h ≤ work D (rotated h r) h k ∧
      (d = D → work D (rotated h r) h k = prefixCost r d h) := by sorry

theorem rotation_prefix {r h k d : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + d * (r + 1) < h) :
    2 * work d (rotated h r) h k + d * (d - 1) * (r + 1) = 2 * d * (h + 3) := by sorry

theorem exact_rotation {r h k : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + budget (h + 1) * (r + 1) < h) :
    let D := budget (h + 1)
    2 * work D (rotated h r) h k + D * (D - 1) * (r + 1) = 2 * D * (h + 3) := by sorry

theorem descending_exact {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    work (d + 3) a h k = (h + 3) + (p + v + 1) + (p + v - 1) + prefixCost 2 d (v - 3) := by sorry

theorem descending_rotation {h r k d : Nat}
    (P : Plan (r - r / 2) (r / 2) h k d) :
    work (d + 3) (decreasing h r) h k =
      h + 3 + (r + 1) + (r - 1) + prefixCost 2 d (r / 2 - 3) := by sorry

theorem descending_formula {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    2 * work (d + 3) a h k + 3 * (d * (d - 1)) =
      2 * (h + 3 + 2 * (p + v)) + 2 * d * v := by sorry

theorem plan_of_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    Plan (r - r / 2) (r / 2) h (h / 2) d := by sorry

theorem median_cost_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    (d + 3) * (h / 5) ≤ medianCost h (d + 3) r := by sorry

theorem good_count (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    h / 2 - 6 * d - 55 ≤ total (fun r => if good h d r then 1 else 0) (h + 1) := by sorry

theorem phase_lower (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    (h / 2 - 6 * d - 55) * ((d + 3) * (h / 5)) ≤ total (medianCost h (d + 3)) (h + 1) := by sorry

theorem work_cap (d : Nat) (a : Keys) (h k : Nat) :
    work d a h k ≤ d * (2 * h + 4) := by sorry

theorem phase_upper (h D : Nat) :
    total (medianCost h D) (h + 1) ≤ (h + 1) * (D * (2 * h + 4)) := by sorry

theorem uniform_descending (n : Nat) (hn : 4096 ≤ n) :
    (n / 3) * (budget n * (n / 6)) ≤ total (medianCost (n - 1) (budget n)) n ∧
    total (medianCost (n - 1) (budget n)) n ≤ n * (budget n * (2 * n + 2)) := by sorry

theorem long_budget (n : Nat) (hn : 4096 ≤ n) :
    (n / 3) * (((n - 1) / 64) * (n / 6)) ≤ total (medianCost (n - 1) ((n - 1) / 64)) n := by sorry

theorem run_upper {U n c : Nat} {st : Stage} (x : Run U st n c) :
    c ≤ coefficient st * (U * n) := by sorry

theorem full_average (n U : Nat) (hn : 4096 ≤ n) (cost : Nat → Nat)
    (contains : ∀ r, r < n → medianCost (n - 1) (budget n) r ≤ cost r)
    (model : ∀ r, r < n → Run U .fresh n (cost r)) :
    (n / 3) * (budget n * (n / 6)) ≤ total cost n ∧ total cost n ≤ n * (30 * (U * n)) := by sorry

end IntroselectChallenge
