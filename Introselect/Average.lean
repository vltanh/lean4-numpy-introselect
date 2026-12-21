module

public import Introselect.Descending

@[expose] public section

namespace Introselect

theorem extra {f : Nat → Nat} {l u w : Nat} (lu : l ≤ u)
    (b : ∀ i, l ≤ i → i < u → w ≤ f i) :
    total f l + (u - l) * w ≤ total f u := by
  induction u with
  | zero => simp [show l = 0 by omega]
  | succ u ih =>
    by_cases eq : l = u + 1
    · simp [eq]
    · have t := ih (by omega) (fun i hi hu => b i hi (by omega))
      have := b u (by omega) (by omega)
      rw [show u + 1 - l = (u - l) + 1 by omega, Nat.succ_mul, total]
      omega

theorem total_mono (f : Nat → Nat) {l u : Nat} (lu : l ≤ u) :
    total f l ≤ total f u := by
  simpa using extra (f := f) (w := 0) lu (by intros; omega)

theorem plan_of_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    Plan (r - r / 2) (r / 2) h (h / 2) d := by
  obtain ⟨l, u, g⟩ := G
  constructor
  · constructor <;> omega
  all_goals omega

theorem median_cost_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    (d + 3) * (h / 5) ≤ medianCost h (d + 3) r := by
  have P := plan_of_good big G
  obtain ⟨l, u, g⟩ := G
  unfold medianCost
  rw [descending_rotation P, Nat.add_mul]
  have := prefix_lower 2 d (h / 5) (r / 2 - 3) (by omega)
  omega

/-- Sum the contribution of the disjoint intervals of certified offsets. -/
theorem total_good {h d w : Nat} {f : Nat → Nat} (big : 64 * (d + 3) ≤ h)
    (bound : ∀ r, good h d r → w ≤ f r) :
    (h / 2 - 6 * d - 55) * w ≤ total f (h + 1) := by
  let l := h / 2 + 3 * d + 20
  let a := 2 * h / 3 - 12 + 1
  let b := 2 * h / 3 + 3 * d + 12
  let u := h - 10 + 1
  have A := extra (l := l) (u := a) (f := f) (w := w) (by unfold l a; omega)
    (fun i hi hu => bound i (by unfold l at hi; unfold a at hu; unfold good; omega))
  have B := extra (l := b) (u := u) (f := f) (w := w) (by unfold b u; omega)
    (fun i hi hu => bound i (by unfold b at hi; unfold u at hu; unfold good; omega))
  have mid := total_mono f (l := a) (u := b) (by unfold a b; omega)
  have end' := total_mono f (l := u) (u := h + 1) (by unfold u; omega)
  have num : h / 2 - 6 * d - 55 ≤ a - l + (u - b) := by unfold a l u b; omega
  have X := Nat.mul_le_mul_right w num
  rw [Nat.add_mul] at X
  omega

/-- Number of certified offsets among the right shifts from zero through h. -/
theorem good_count (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    h / 2 - 6 * d - 55 ≤ total (fun r => if good h d r then 1 else 0) (h + 1) := by
  simpa using total_good (w := 1) (f := fun r => if good h d r then 1 else 0)
    big (fun r hr => by simp [hr])

/-- Sum the median costs over every shift, including the uncertified offsets. -/
theorem phase_lower (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    (h / 2 - 6 * d - 55) * ((d + 3) * (h / 5)) ≤ total (medianCost h (d + 3)) (h + 1) :=
  total_good big (fun _ => median_cost_good big)

theorem total_bound (f : Nat → Nat) (n w : Nat) (cap : ∀ i, f i ≤ w) :
    total f n ≤ n * w := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.succ_mul]; exact Nat.add_le_add ih (cap n)

theorem phase_upper (h D : Nat) :
    total (medianCost h D) (h + 1) ≤ (h + 1) * (D * (2 * h + 4)) :=
  total_bound _ _ _ (fun _ => work_cap _ _ _ _)

theorem room_for_budget {n : Nat} (big : 4096 ≤ n) :
    64 * budget n < n ∧ 3 ≤ budget n := by
  have low : 12 ≤ n.log2 := (Nat.le_log2 (by omega)).2 (by simpa using big)
  have aux (t : Nat) (ht : 12 ≤ t) : 128 * t < 2 ^ t := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases e : t = 11
      · subst t; decide
      · have := ih (by omega)
        rw [Nat.pow_succ]; omega
  have := aux _ low
  have := Nat.log2_self_le (n := n) (by omega)
  unfold budget; omega

/-- Bounds for the uniform mean at logarithmic depth, with the denominator cleared. -/
theorem uniform_descending (n : Nat) (hn : 4096 ≤ n) :
    (n / 3) * (budget n * (n / 6)) ≤ total (medianCost (n - 1) (budget n)) n ∧
    total (medianCost (n - 1) (budget n)) n ≤ n * (budget n * (2 * n + 2)) := by
  obtain ⟨fit, large⟩ := room_for_budget hn
  have L := phase_lower (n - 1) (budget n - 3) (by omega)
  have U := phase_upper (n - 1) (budget n)
  rw [show budget n - 3 + 3 = budget n by omega, show n - 1 + 1 = n by omega] at L
  rw [show n - 1 + 1 = n by omega, show 2 * (n - 1) + 4 = 2 * n + 2 by omega] at U
  refine ⟨?_, U⟩
  exact Nat.le_trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))) L

end Introselect
