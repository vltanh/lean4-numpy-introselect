module

public import Introselect.Endgame

/-! Analysis of the third partition of a cyclically shifted descending input.
The two half-lengths v and p have p = v or p = v+1. -/

@[expose] public section

namespace Introselect

def target (p v e t : Nat) : Nat :=
  if t = p - 1 then p + v - 4 else if t = e then p + v - 2
  else if t = p + v - 4 then p + v - 3 else if t < e then t + 1 else t

structure Mirror (p v e i j : Nat) (a : Keys) : Prop where
  hi : ∀ t, i ≤ t → t < v - 3 → a t = p + v - 3 - t
  hole : a (v - 3) < p
  big : a (v - 2) = p + v - 4
  small : ∀ t, v - 2 < t → t < j → t ≠ e → a t < p
  mark : a e = p + v - 2
  done : ∀ t, j ≤ t → t ≤ p + v - 4 → a t = target p v e t
  balance : j = p + (v - 3 - i) + if e < j then 1 else 0

theorem mirror_step {p v e i j : Nat} {a : Keys}
    (H : Limits p v e) (hi : 2 ≤ i) (small : i < v - 3) (A : Mirror p v e i j a) :
    ∃ q, i < q ∧ q < j ∧ p < a i ∧ fromRight a p j = q ∧
      Mirror p v e (i + 1) q (exchange a i q) := by
  obtain ⟨sz, h1, h2, el, er⟩ := H
  let q := if j - 1 = e then j - 2 else j - 1
  have rel := A.balance
  have qdata : p ≤ q ∧ q < j ∧ q ≠ e ∧ j ≤ p + v - 4 ∧
      (∀ t, q < t → t < j → t = e) ∧
      (q = p + (v - 3 - (i + 1)) + if e < q then 1 else 0) ∧
      ((if q < e then q + 1 else q) = p + v - 3 - i) := by
    unfold q
    split at rel <;> split <;> (repeat' first | split | constructor | intro) <;> omega
  obtain ⟨qp, qj, qe, ju, gap, bal, raw⟩ := qdata
  have lt := A.hi i (by omega) small
  have mr := A.mark
  have back : fromRight a p j = q := by
    apply right_span _ _ qj (A.small q (by omega) qj qe)
    intro t l u; rw [gap t l u]; omega
  refine ⟨q, by omega, qj, by omega, back, ?_⟩
  have far (t : Nat) (ti : i < t) (tq : t < q) : exchange a i q t = a t := by
    simp [exchange, show t ≠ i by omega, show t ≠ q by omega]
  constructor
  · intro t it tv; rw [far t (by omega) (by omega), A.hi t (by omega) tv]
  · rw [far _ (by omega) (by omega)]; exact A.hole
  · rw [far _ (by omega) (by omega)]; exact A.big
  · intro t tv tq ne; rw [far _ (by omega) tq]; exact A.small t tv (by omega) ne
  · simp [exchange, show e ≠ i by omega, Ne.symm qe, mr]
  · intro t tq th
    by_cases eq : t = q
    · subst t
      simp only [exchange, ite_eq_right (show q ≠ i by omega), ite_true, target,
        ite_eq_right (show q ≠ p - 1 by omega), ite_eq_right qe,
          ite_eq_right (show q ≠ p + v - 4 by omega)]
      exact lt.trans raw.symm
    · rw [show exchange a i q t = a t by simp [exchange, eq, show t ≠ i by omega]]
      by_cases tj : j ≤ t
      · exact A.done t tj th
      · rw [gap t (by omega) (by omega)]
        simp [target, show e ≠ p - 1 by omega, mr]
  · exact bal

theorem mirror_finish {p v e f : Nat} {a : Keys} (H : Limits p v e) (fuel : v ≤ f)
    (A : Mirror p v e (v - 3) p a) :
    let x := scan p f a (v - 3) p
    x.cut = p - 2 ∧ x.tests = (p - (v - 3)) + (p - (p - 2)) ∧
    ∀ t, p - 1 ≤ t → t ≤ p + v - 4 → x.keys t = target p v e t := by
  obtain ⟨sz, h1, h2, el, er⟩ := H
  have big := A.big
  have small := A.small (p - 1) (by omega) (by omega) (by omega)
  have back := right_one (a := a) (j := p) (c := p) (by omega) small
  let b := exchange a (v - 2) (p - 1)
  have last : p < b (p - 1) := by
    simp [b, exchange, show p - 1 ≠ v - 2 by omega, big]; omega
  have low (t : Nat) (tv : v - 2 ≤ t) (tp : t ≤ p - 2) : b t < p := by
    by_cases eq : t = v - 2
    · simpa [b, exchange, eq] using small
    · simpa [b, exchange, eq, show t ≠ p - 1 by omega] using
        A.small t (by omega) (by omega) (by omega)
  have first := A.hole
  obtain ⟨l, eq⟩ : ∃ l, f = l + 1 + 1 := ⟨f - 2, by omega⟩
  rw [eq, scan, ite_eq_left first, show v - 3 + 1 = v - 2 by omega,
    scan, ite_eq_right (show ¬ a (v - 2) < p by omega)]
  simp only [back, ite_eq_right (show ¬p - 1 < v - 2 by omega)]
  have eq2 : p - 2 + 1 = p - 1 := by omega
  have e1 : p < b (p - 2 + 1) := by rw [eq2]; exact last
  rw [cross _ (exchange a (v - 2) (p - 1)) (q := p - 2) (by omega) (by omega)
    (by omega) (low _ (by omega) (by omega))
    (fun t tv tp => low t (by omega) tp) e1 (by intros; omega)]
  refine ⟨rfl, by simp only [Result.charge]; omega, ?_⟩
  intro t tp th
  change exchange b 0 (p - 2) t = _
  by_cases same : t = p - 1
  · subst t
    simp [b, exchange, show p - 1 ≠ 0 by omega, show p - 1 ≠ p - 2 by omega,
      show p - 1 ≠ v - 2 by omega, big, target]
  · simp only [b, exchange, ite_eq_right (show t ≠ 0 by omega), ite_eq_right (show t ≠ p - 2 by omega),
      ite_eq_right (show t ≠ v - 2 by omega), ite_eq_right same]
    exact A.done t (by omega) th

theorem mirror_scan {p v e : Nat} (H : Limits p v e) (f : Nat) {a : Keys} {i j : Nat}
    (hi : 2 ≤ i) (iv : i ≤ v - 3) (fuel : 2 * v - 3 ≤ f + i) (A : Mirror p v e i j a) :
    let x := scan p f a i j
    x.cut = p - 2 ∧ x.tests = (p - i) + (j - (p - 2)) ∧
    ∀ t, p - 1 ≤ t → t ≤ p + v - 4 → x.keys t = target p v e t := by
  have sz := H.size
  have h1 := H.half
  have el := H.el
  induction f generalizing a i j with
  | zero => omega
  | succ f ih =>
    by_cases eq : i = v - 3
    · subst i
      have bj := A.balance
      have eq : j = p := by split at bj <;> omega
      subst j
      exact mirror_finish H (by omega) A
    · obtain ⟨q, iq, qj, big, back, B⟩ := mirror_step H hi (by omega) A
      have bal := B.balance
      obtain ⟨cut, tests, done⟩ := ih (by omega) (by omega) (by omega) B
      rw [scan, ite_eq_right (by omega)]
      simp only [back, ite_eq_right (show ¬q < i by omega), Result.charge]
      exact ⟨cut, by omega, done⟩

end Introselect
