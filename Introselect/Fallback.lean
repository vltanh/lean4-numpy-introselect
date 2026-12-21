import Introselect.Average

namespace Introselect

/-!
An independent recurrence certificate for the upper bound.  U is a
common cost allowance per input key.  The numerical bounds at a split
are explicit hypotheses on a run, not claimed here as a C++ refinement.
For the original code U grows with the top-level logarithmic budget.
For the cumulative-work variant U can be a constant.
-/
inductive Stage where
  | fresh
  | fallback

inductive Run (U : Nat) : Stage → Nat → Nat → Prop where
  | done {st n c} (localBound : c ≤ U*n) : Run U st n c
  | switch {n m warm rest} (smaller : m ≤ n) (cost : warm ≤ U*n)
      (stopper : Run U .fallback m rest) : Run U .fresh n (warm+rest)
  | split {n groups retained own find recur}
      (blocks : 5*groups ≤ n) (progress : 4*retained ≤ 3*n) (localBound : own ≤ U*n)
      (pivot : Run U .fresh groups find) (next : Run U .fallback retained recur) :
      Run U .fallback n (own+find+recur)

def coefficient : Stage → Nat
  | .fresh => 30
  | .fallback => 29

theorem run_upper {U n c : Nat} {st : Stage} (x : Run U st n c) :
    c ≤ coefficient st * (U*n) := by
  induction x with
  | @done stage n c h => cases stage <;> simp only [coefficient] <;> omega
  | @switch n m warm rest smaller cost stopper ih =>
    have := Nat.mul_le_mul_left U smaller
    simp only [coefficient] at ih ⊢
    omega
  | @split n groups retained own find recur blocks progress localBound pivot next ih1 ih2 =>
    have a := Nat.mul_le_mul_left U blocks
    have b := Nat.mul_le_mul_left U progress
    rw [Nat.mul_left_comm U 5] at a
    rw [Nat.mul_left_comm U 4, Nat.mul_left_comm U 3] at b
    simp only [coefficient] at ih1 ih2 ⊢
    omega

/-- Any complete cost extending the proved ordinary comparisons and
obeying the recurrence inherits both bounds after summing over shifts. -/
theorem full_average (n U : Nat) (hn : 4096 ≤ n) (cost : Nat → Nat)
    (contains : ∀ r, r < n → medianCost (n-1) (budget n) r ≤ cost r)
    (model : ∀ r, r < n → Run U .fresh n (cost r)) :
    (n/3)*(budget n*(n/6)) ≤ total cost n ∧ total cost n ≤ n*(30*(U*n)) := by
  have aux (m : Nat) (hm : m ≤ n) :
      total (medianCost (n-1) (budget n)) m ≤ total cost m ∧
      total cost m ≤ m*(30*(U*n)) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      obtain ⟨lo,hi⟩ := ih (by omega)
      have cap := run_upper (model m hm)
      simp only [coefficient] at cap
      rw [total, total, Nat.succ_mul]
      exact ⟨Nat.add_le_add lo (contains m hm),Nat.add_le_add hi cap⟩
  obtain ⟨l,u⟩ := aux n (by omega)
  exact ⟨Nat.le_trans (uniform_descending n hn).1 l,u⟩

/-- The same cyclic-shift family has quadratic *mean* comparison cost
if the median-of-three phase is allowed a linear number of passes. -/
theorem long_budget (n : Nat) (hn : 4096 ≤ n) :
    (n/3)*(((n-1)/64)*(n/6)) ≤ total (medianCost (n-1) ((n-1)/64)) n := by
  let D := (n-1)/64
  have L := phase_lower (n-1) (D-3) (by unfold D; omega)
  rw [show D-3+3=D by unfold D; omega,show n-1+1=n by omega] at L
  exact Nat.le_trans (Nat.mul_le_mul (by unfold D; omega) (Nat.mul_le_mul_left _ (by omega))) L
end Introselect
