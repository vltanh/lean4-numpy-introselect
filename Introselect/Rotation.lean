module

public import Introselect.Band

@[expose] public section

namespace Introselect

theorem prefix_identity (r d h : Nat) (fit : d * (r + 1) ≤ h) :
    2 * prefixCost r d h + d * (d - 1) * (r + 1) = 2 * d * (h + 3) := by
  induction d generalizing h with
  | zero => simp [prefixCost]
  | succ d ih =>
    rw [Nat.succ_mul] at fit
    rw [prefixCost, Nat.add_sub_cancel]
    have H := ih (h - r - 1) (by omega)
    have add : h + 3 = (h - r - 1 + 3) + (r + 1) := by omega
    have t : d * d = d * (d - 1) + d := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; exact Nat.mul_succ _ _
    have aux : (d + 1) * d * (r + 1) = d * (d - 1) * (r + 1) + 2 * d * (r + 1) := by
      rw [Nat.succ_mul, t, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul]
      omega
    rw [aux, Nat.mul_succ 2 d, Nat.add_mul,
      show 2 * d * (h + 3) = 2 * d * (h - r - 1 + 3) + 2 * d * (r + 1)
      by rw [← Nat.mul_add, ← add], Nat.mul_add]
    omega

theorem prefix_lower (r d b h : Nat) (fit : b + d * (r + 1) ≤ h) :
    d * b ≤ prefixCost r d h := by
  induction d generalizing h with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul] at fit
    have := ih (h - r - 1) (by omega)
    rw [prefixCost, Nat.succ_mul]
    omega

/-- The measured cost up to the actual cap includes the certified prefix.
The equality when d = D counts all ordinary passes on this family. -/
theorem band_run {r b w h k d D : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hk : k ≤ b)
    (hd : d ≤ D) (fit : b + d * (r + 1) < h)
    (hw : (w = 1 ∧ h / 2 = b) ∨ (w = b ∧ h / 2 < b))
    (A : Band r b w h a) :
    prefixCost r d h ≤ work D a h k ∧
      (d = D → work D a h k = prefixCost r d h) := by
  induction d generalizing D w h a with
  | zero =>
    constructor
    · simp [prefixCost]
    · intro e; subst D; rfl
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      rw [Nat.succ_mul] at fit
      obtain ⟨cut, tests, B⟩ := one_pass hr hb (by omega) hw A
      have next := ih (D := D) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) B
      rw [prefixCost, work, ite_eq_right (by omega)]
      simp only [cut, tests, ite_eq_right (show h - r ≠ k by omega),
        ite_eq_left (show k < h - r by omega),
        Nat.min_eq_right (show h - r - 1 ≤ h by omega)]
      exact ⟨Nat.add_le_add_left next.1 _, fun e => congrArg _ (next.2 (by omega))⟩

theorem rotated_band (h r b : Nat) (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hs : b < h) :
    Band r b 1 h (rotated h r) := by
  constructor
  · simp only [rotated, ite_eq_left (show 0 < r by omega)]; omega
  · intro t ht ht'
    unfold rotated Hot
    split <;> split <;> omega
  · intro t ht ht'
    simp [rotated, show ¬t < r by omega]

theorem rotation_run {r h k d D : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (hd : d ≤ D) (fit : h / 2 + d * (r + 1) < h) :
    prefixCost r d h ≤ work D (rotated h r) h k ∧
      (d = D → work D (rotated h r) h k = prefixCost r d h) :=
  band_run hr hb hk hd fit (Or.inl ⟨rfl, rfl⟩) (rotated_band h r _ hr hb (by omega))

/-- Exact comparison count for any fitting prefix of an increasing rotation. -/
theorem rotation_prefix {r h k d : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + d * (r + 1) < h) :
    2 * work d (rotated h r) h k + d * (d - 1) * (r + 1) = 2 * d * (h + 3) := by
  rw [(rotation_run hr hb hk (Nat.le_refl _) fit).2 rfl]
  exact prefix_identity _ _ _ (by omega)

theorem exact_rotation {r h k : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + budget (h + 1) * (r + 1) < h) :
    let D := budget (h + 1)
    2 * work D (rotated h r) h k + D * (D - 1) * (r + 1) = 2 * D * (h + 3) :=
  rotation_prefix hr hb hk fit

end Introselect
