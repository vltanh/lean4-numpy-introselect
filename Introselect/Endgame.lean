module

public import Introselect.Segments

@[expose] public section

namespace Introselect

/-- An exceptional peak and an ordered tail force each pass to discard three keys. -/
structure Rim (p b z h : Nat) (a : Keys) : Prop where
  first : p + h - 2 < a 0
  last : p + h - 2 < a h
  peak : a 0 < a z ∧ a h < a z
  low : ∀ t, 1 ≤ t → t ≤ b → t ≠ z → a t ≤ p + b - 1
  tail : ∀ t, b < t → t < h → a t = p + t - 1

theorem rim_pass {p b z h : Nat} {a : Keys}
    (hz : 2 ≤ z) (zm : z ≠ h / 2) (zb : z ≤ b)
    (mb : h / 2 ≤ b) (room : b + 3 < h) (A : Rim p b z h a) :
    let x := partition a h
    x.cut = h - 2 ∧ x.tests = h + 3 ∧ Rim p b z (h - 3) x.keys := by
  let u := prepare a h
  have mm : 2 ≤ h / 2 := by omega
  have hm := A.low (h / 2) (by omega) mb (Ne.symm zm)
  have h0 := A.first
  have hh := A.last
  obtain ⟨s1, s2⟩ := A.peak
  have prep : u = exchange (if a h < a 0 then exchange a h 0 else a) (h / 2) 1 := by
    unfold u prepare
    simp only [ite_eq_right (show ¬a h < a (h / 2) by omega)]
    split
    · simp only [exchange, ite_eq_right (show 0 ≠ h by omega), ite_true,
        ite_eq_right (show h / 2 ≠ h by omega), ite_eq_right (show h / 2 ≠ 0 by omega),
        ite_eq_right (show ¬a h < a (h / 2) by omega)]
    · rw [ite_eq_right (by omega)]
  have mid (t : Nat) (ht : 1 ≤ t) (th : t < h) :
      u t = if t = h / 2 then a 1 else if t = 1 then a (h / 2) else a t := by
    rw [prep]; split <;> simp [exchange, show 1 ≠ h by omega, show h / 2 ≠ h by omega,
      show h / 2 ≠ 0 by omega, show t ≠ h by omega, show t ≠ 0 by omega]
  have piv : u 0 = a h ∨ u 0 = a 0 := by
    rw [prep]; split <;> simp [exchange, show 0 ≠ h / 2 by omega, show 0 ≠ h by omega]
  have uz : u 0 < u z := by
    rw [mid z (by omega) (by omega), ite_eq_right zm, ite_eq_right (show z ≠ 1 by omega)]
    omega
  have body (t : Nat) (ht : 1 ≤ t) (tb : t ≤ b) (ne : t ≠ z) : u t ≤ p + b - 1 := by
    rw [mid t ht (by omega)]
    have := A.low 1 (by omega) (by omega) (by omega)
    have := A.low t ht tb ne
    split
    · omega
    · split <;> omega
  have tail (t : Nat) (bt : b < t) (th : t < h) : u t = p + t - 1 := by
    rw [mid t (by omega) th, ite_eq_right (by omega), ite_eq_right (by omega), A.tail t bt th]
  have before (t : Nat) (ht : 2 ≤ t) (tz : t < z) : u t < u 0 := by
    have := body t (by omega) (by omega) (by omega)
    omega
  have q1 := tail (h - 1) (by omega) (by omega)
  have q2 := tail (h - 2) (by omega) (by omega)
  let v := exchange u z (h - 1)
  have v1 : u 0 < v (h - 1) := by simpa [v, exchange, show h - 1 ≠ z by omega] using uz
  have v2 : v (h - 2) = p + (h - 2) - 1 := by
    simpa [v, exchange, show h - 2 ≠ z by omega, show h - 2 ≠ h - 1 by omega] using q2
  have rest (t : Nat) (ht : z + 1 ≤ t) (th : t ≤ h - 2) : v t < u 0 := by
    have ev : v t = u t := by simp [v, exchange, show t ≠ z by omega, show t ≠ h - 1 by omega]
    by_cases e : t ≤ b
    · have := body t (by omega) e (by omega); omega
    · have := tail t (by omega) (by omega); omega
  have result : partition a h = ⟨h - 2, exchange v 0 (h - 2), h + 3⟩ := by
    change (scan (u 0) (h + 1) u 2 h).charge 3 = _
    rw [left_span _ _ _ (by omega) (by omega) before]
    have f : h + 1 - (z - 2) = (h + 2 - z) + 1 := by omega
    have e := right_one (j := h) (a := u) (c := u 0) (by omega) (by omega)
    rw [f, scan, ite_eq_right (by omega)]
    simp only [e, ite_eq_right (show ¬h - 1 < z by omega)]
    have stay : h - 2 + 1 = h - 1 := by omega
    have hi : u 0 < v (h - 2 + 1) := by rw [stay]; exact v1
    rw [cross _ (exchange u z (h - 1)) (q := h - 2) (by omega) (by omega)
      (by omega) (show v (h - 2) < u 0 by omega) rest hi (by intros; omega)]
    simp only [Result.charge, v]
    congr 1
    omega
  rw [result]
  refine ⟨rfl, rfl, ?_⟩
  change Rim p b z (h - 3) (exchange v 0 (h - 2))
  have q3 := tail (h - 3) (by omega) (by omega)
  have peak : exchange v 0 (h - 2) z = u (h - 1) := by
    simp [v, exchange, show z ≠ 0 by omega, show z ≠ h - 2 by omega]
  have first : exchange v 0 (h - 2) 0 = p + (h - 2) - 1 := by simpa [exchange] using v2
  have clean (t : Nat) (ht : 1 ≤ t) (th : t ≤ h - 3) (ne : t ≠ z) :
      exchange v 0 (h - 2) t = u t := by
    simp [v, exchange, ne, show t ≠ 0 by omega, show t ≠ h - 2 by omega, show t ≠ h - 1 by omega]
  have last := clean (h - 3) (by omega) (by omega) (by omega)
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ?_, ?_⟩
  · intro t ht tb ne; rw [clean t ht (by omega) ne]; exact body t ht tb ne
  · intro t tb th; rw [clean t (by omega) (by omega) (by omega)]; exact tail t tb (by omega)

theorem rim_run {p b z h k d : Nat} {a : Keys}
    (hz : 2 ≤ z) (zb : z ≤ b) (mb : h / 2 ≤ b)
    (avoid : 2 * z + 1 + 3 * d < h ∨ h / 2 < z)
    (room : b + 3 * d < h) (rank : k + 3 * d ≤ h) (A : Rim p b z h a) :
    work d a h k = prefixCost 2 d h := by
  induction d generalizing h a with
  | zero => rfl
  | succ d ih =>
    obtain ⟨cut, tests, B⟩ := rim_pass hz (by omega) zb mb (by omega) A
    have tail := ih (by omega) (by omega) (by omega) (by omega) B
    rw [prefixCost, work, ite_eq_right (by omega)]
    simp only [cut, tests, ite_eq_right (show h - 2 ≠ k by omega),
      ite_eq_left (show k < h - 2 by omega),
      Nat.min_eq_right (show h - 3 ≤ h by omega), show h - 2 - 1 = h - 3 by omega, tail]

end Introselect
