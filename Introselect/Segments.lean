module

public import Introselect.Rotation

@[expose] public section

namespace Introselect

/-- Skip a whole already-correct part of the left scan. -/
theorem left_span (p : Nat) (a : Keys) (j : Nat) {i t f : Nat}
    (it : i ≤ t) (ft : t < i + f)
    (ok : ∀ u, i ≤ u → u < t → a u < p) :
    scan p f a i j = (scan p (f - (t - i)) a t j).charge (t - i) := by
  induction f generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases e : i = t
    · subst i; simp [Result.charge]
    · rw [scan, ite_eq_left (ok i (by omega) (by omega)),
        ih (i := i + 1) (by omega) (by omega) (fun u hu ht => ok u (by omega) ht),
        show f + 1 - (t - i) = f - (t - (i + 1)) by omega,
        show t - i = t - (i + 1) + 1 by omega]
      simp [Result.charge, Nat.add_assoc]

theorem right_span (p : Nat) (a : Keys) {j q : Nat} (qj : q < j)
    (low : a q < p) (high : ∀ t, q < t → t < j → p < a t) :
    fromRight a p j = q := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [fromRight]
    by_cases e : q = j
    · subst q; rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (high j (by omega) (by omega))]
      exact ih (by omega) (fun t ht hj => high t ht (by omega))

/-- When two ordered sides meet, the remaining pass is just the pivot exchange. -/
theorem cross (p : Nat) (a : Keys) {i f j q : Nat}
    (iq : i ≤ q + 1) (fq : q + 1 < i + f) (qj : q < j)
    (lo : a q < p) (left : ∀ t, i ≤ t → t ≤ q → a t < p)
    (hi : p < a (q + 1)) (right : ∀ t, q < t → t < j → p < a t) :
    scan p f a i j = ⟨q, exchange a 0 q, (q + 2 - i) + (j - q)⟩ := by
  rw [left_span p a j iq fq (fun t ht ht' => left t ht (by omega))]
  obtain ⟨m, hm⟩ : ∃ m, f - (q + 1 - i) = m + 1 := ⟨f - (q + 1 - i) - 1, by omega⟩
  rw [hm, scan, ite_eq_right (show ¬a (q + 1) < p by omega)]
  simp only [right_span p a qj lo right, ite_eq_left (Nat.lt_succ_self q), Result.charge]
  congr 1
  omega

/-- The first key is the pivot. The sentinel swap preserves the division
between smaller and larger keys. -/
theorem clear_cut {a : Keys} {h q : Nat} (m : 2 ≤ h / 2) (mq : h / 2 < q) (qh : q < h)
    (low : ∀ t, 1 ≤ t → t ≤ q → a t < a 0)
    (high : ∀ t, q < t → t ≤ h → a 0 < a t) :
    partition a h = ⟨q, exchange (exchange a (h / 2) 1) 0 q, h + 3⟩ := by
  have hm := low (h / 2) (by omega) (by omega)
  have hh := high h (by omega) (by omega)
  have prep : prepare a h = exchange a (h / 2) 1 := by
    simp only [prepare, ite_eq_right (show ¬a h < a (h / 2) by omega),
      ite_eq_right (show ¬a h < a 0 by omega), ite_eq_right (show ¬a 0 < a (h / 2) by omega)]
  let x := exchange a (h / 2) 1
  have x0 : x 0 = a 0 := by simp [x, exchange, show 0 ≠ h / 2 by omega]
  have lo : ∀ t, 2 ≤ t → t ≤ q → x t < a 0 := by
    intro t ht ht'
    unfold x exchange
    split
    · exact low 1 (by omega) (by omega)
    · split
      · omega
      · exact low t (by omega) ht'
  have hi : ∀ t, q < t → t ≤ h → a 0 < x t := by
    intro t ht ht'
    simpa [x, exchange, show t ≠ h / 2 by omega, show t ≠ 1 by omega] using high t ht ht'
  unfold partition
  simp only [prep]
  change (scan (x 0) (h + 1) x 2 h).charge 3 = _
  rw [x0, cross (a 0) x (q := q) (by omega) (by omega) qh (lo q (by omega) (by omega))
    lo (hi (q + 1) (by omega) (by omega)) (fun t ht ht' => hi t ht (by omega))]
  simp only [Result.charge, x]
  congr 1
  omega

end Introselect
