module

public import Introselect.Entry

@[expose] public section

namespace Introselect

theorem third_pass {a : Keys} {h v p : Nat}
    (L : Limits p v (h / 2 - 2)) (A : Runway (p + v) h a) :
    let y := partition (entry a h p v) (p + v - 4)
    y.cut = p - 2 ∧ y.tests = p + v - 1 ∧
      ∀ t, p - 1 ≤ t → t ≤ p + v - 4 → y.keys t = target p v (h / 2 - 2) t := by
  obtain ⟨piv, M⟩ := third_ready L A
  have h1 := L.half
  have sz := L.size
  obtain ⟨cut, tests, tail⟩ := mirror_scan L (p + v - 4 + 1) (by omega) (by omega) (by omega) M
  simp only [partition, Result.charge, piv]
  exact ⟨cut, by omega, tail⟩

theorem make_rim {x : Keys} {p v e z b : Nat} (H : Limits p v e)
    (ez : e = p - 1 + z) (zb : z ≤ b) (small : b < v - 3)
    (tail : ∀ t, p - 1 ≤ t → t ≤ p + v - 4 → x t = target p v e t) :
    Rim p b z (v - 3) (dropKeys x (p - 2)) := by
  obtain ⟨sz, h1, h2, el, er⟩ := H
  let u := dropKeys x (p - 2)
  have E (t : Nat) (ht : t ≤ v - 3) : u t = target p v e (t + (p - 2) + 1) :=
    tail _ (by omega) (by omega)
  have f : u 0 = p + v - 4 := by
    rw [E _ (by omega)]; unfold target; rw [ite_eq_left (by omega)]
  have l : u (v - 3) = p + v - 3 := by
    rw [E _ (by omega)]; unfold target; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  have peak : u z = p + v - 2 := by
    rw [E _ (by omega)]; unfold target; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  change Rim _ _ _ _ u
  constructor
  · omega
  · omega
  · constructor <;> omega
  · intro t ht tb ne
    rw [E _ (by omega)]; unfold target
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split <;> omega
  · intro t bt th
    rw [E _ (by omega)]; unfold target
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega

theorem descending_exact {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    work (d + 3) a h k = (h + 3) + (p + v + 1) + (p + v - 1) + prefixCost 2 d (v - 3) := by
  have lim := P.lim
  have sz := lim.size
  have el := lim.el
  have h1 := lim.half
  have hl := P.length
  have ka := P.above
  have kb := P.below
  have b := P.space
  have s := P.safe
  have z : 2 ≤ h / 2 - p - 1 := by omega
  obtain ⟨cut, tests, tail⟩ := third_pass lim A
  have R := make_rim (z := h / 2 - p - 1) (b := max (h / 2 - p - 1) ((v - 3) / 2)) lim
    (by omega) (by omega) (by omega) tail
  have last := rim_run (k := k - 2 - (p - 2) - 1) z (by omega) (by omega) s b (by omega) R
  rw [work, ite_eq_right (by omega), first_pass lim hl A]
  simp only [ite_eq_right (show p + v - 1 ≠ k by omega), ite_eq_left (show k < p + v - 1 by omega),
    show p + v - 1 - 1 = p + v - 2 by omega, Nat.min_eq_right (show p + v - 2 ≤ h by omega)]
  rw [work, ite_eq_right (by omega), first_two lim A]
  simp only [ite_eq_right (show 1 ≠ k by omega), ite_eq_right (show ¬k < 1 by omega),
    show p + v - 2 - 1 - 1 = p + v - 4 by omega, show k - 1 - 1 = k - 2 by omega]
  change h + 3 + (p + v + 1 + work (d + 1) (entry a h p v) (p + v - 4) (k - 2)) = _
  rw [work, ite_eq_right (by omega)]
  simp only [cut, tests, ite_eq_right (show p - 2 ≠ k - 2 by omega),
    ite_eq_right (show ¬k - 2 < p - 2 by omega),
    show p + v - 4 - (p - 2) - 1 = v - 3 by omega]
  unfold dropKeys at last
  rw [last]
  omega

theorem decreasing_runway {h r : Nat} : Runway r h (decreasing h r) := by
  constructor
  · intro t ht; simp [decreasing, ht]
  · intro t ht th; simp only [decreasing, ite_eq_right (show ¬ t < r by omega)]; omega

theorem descending_rotation {h r k d : Nat}
    (P : Plan (r - r / 2) (r / 2) h k d) :
    work (d + 3) (decreasing h r) h k =
      h + 3 + (r + 1) + (r - 1) + prefixCost 2 d (r / 2 - 3) := by
  have e : r - r / 2 + r / 2 = r := by omega
  have A : Runway (r - r / 2 + r / 2) h (decreasing h r) := by rw [e]; exact decreasing_runway
  simpa only [e] using descending_exact P A

/-- The arithmetic progression in the descending trace, with the denominator cleared. -/
theorem descending_formula {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    2 * work (d + 3) a h k + 3 * (d * (d - 1)) =
      2 * (h + 3 + 2 * (p + v)) + 2 * d * v := by
  have room := P.space
  have size := P.lim.size
  have id := prefix_identity 2 d (v - 3) (by omega)
  rw [show v - 3 + 3 = v by omega] at id
  rw [descending_exact P A]
  omega

end Introselect
