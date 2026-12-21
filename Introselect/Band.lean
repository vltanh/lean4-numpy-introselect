module

public import Introselect.Kernel

/-! A moving interval with an ordered upper band and r large keys.
The first large key sits at zero. The mask records the other r-1. -/

@[expose] public section

namespace Introselect

abbrev Hot (r w t : Nat) : Prop := (2 ≤ t ∧ t < r) ∨ (2 ≤ r ∧ t = w)

def debt (r b i : Nat) : Nat := (r - i) + if 2 ≤ r ∧ i ≤ b then 1 else 0

structure Band (r b w h : Nat) (a : Keys) : Prop where
  head : h - r < a 0
  body : ∀ t, 1 ≤ t → t ≤ b →
    if Hot r w t then h - r < a t else a t ≤ b - r
  tail : ∀ t, b < t → t ≤ h → a t = t - r

/-- The mask moves from 1 to the first middle b. Later middles
are strictly inside the ordinary part of the body. -/
structure Ready (r b c i j : Nat) (a : Keys) : Prop where
  pivot : a 0 = c
  left : a 1 ≤ b - r
  body : ∀ t, 2 ≤ t → t ≤ b → if Hot r b t then
    (if t < i then c - r ≤ a t else c < a t) else a t ≤ b - r
  tail : ∀ t, b < t → t < j → a t = t - r
  stop : c < a j
  count : j = c + 1 + debt r b i

theorem preparation {r b w h : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < h - r)
    (hw : (w = 1 ∧ h / 2 = b) ∨ (w = b ∧ h / 2 < b))
    (A : Band r b w h a) :
    Ready r b (h - r) 2 h (prepare a h) := by
  have hm : 2 ≤ h / 2 := by omega
  have hm' : r ≤ h / 2 := by omega
  have low := A.body (h / 2) (by omega) (by omega)
  rw [ite_eq_right (show ¬Hot r w (h / 2) by unfold Hot; omega)] at low
  have high := A.head
  have last := A.tail h (by omega) (Nat.le_refl h)
  have prep : prepare a h = exchange (exchange a h 0) (h / 2) 1 := by
    have e0 : exchange a h 0 0 = a h := by simp [exchange, show 0 ≠ h by omega]
    have em : exchange a h 0 (h / 2) = a (h / 2) := by
      simp [exchange, show h / 2 ≠ h by omega, show h / 2 ≠ 0 by omega]
    simp only [prepare,
      ite_eq_left (show a h < a 0 by omega), e0, em, ite_eq_right (show ¬a h < a (h / 2) by omega)]
  rw [prep]
  constructor
  · simp [exchange, show 0 ≠ h / 2 by omega, show 0 ≠ h by omega, last]
  · simpa [exchange, show 1 ≠ h / 2 by omega, show h / 2 ≠ h by omega,
      show h / 2 ≠ 0 by omega] using low
  · intro t ht ht'
    by_cases eq : t = h / 2
    · subst t
      have el := A.body 1 (by omega) (by omega)
      simp only [exchange, ite_true, ite_eq_right (show 1 ≠ h by omega),
        ite_eq_right (show (1 : Nat) ≠ 0 by omega), ite_eq_right (show ¬h / 2 < 2 by omega)]
      unfold Hot at *
      split at el <;> split <;> omega
    · simp only [exchange, ite_eq_right eq, ite_eq_right (show t ≠ 1 by omega),
        ite_eq_right (show t ≠ h by omega), ite_eq_right (show t ≠ 0 by omega),
        ite_eq_right (show ¬t < 2 by omega)]
      have el := A.body t (by omega) ht'
      unfold Hot at *
      split at el <;> split <;> omega
  · intro t ht ht'
    simp [exchange, show t ≠ h / 2 by omega, show t ≠ 1 by omega,
      show t ≠ h by omega, show t ≠ 0 by omega, A.tail t ht (by omega)]
  · simpa [exchange, show h ≠ h / 2 by omega, show h ≠ 1 by omega] using high
  · unfold debt
    split <;> omega

theorem proceed {r b c i j : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < c)
    (hi : 2 ≤ i) (hi' : i ≤ c) (A : Ready r b c i j a)
    (cold : ¬ Hot r b i) :
    a i < c ∧ Ready r b c (i + 1) j a := by
  have hj := A.count
  constructor
  · by_cases e : i ≤ b
    · have t := A.body i hi e
      rw [ite_eq_right cold] at t
      omega
    · have t := A.tail i (by omega) (by omega)
      omega
  · refine ⟨A.pivot, A.left, ?_, A.tail, A.stop, ?_⟩
    · intro t ht ht'
      have z := A.body t ht ht'
      by_cases e : Hot r b t
      · have ne : t ≠ i := fun v => cold (v ▸ e)
        simpa only [ite_eq_left e, show (t < i + 1) = (t < i) by apply propext; omega] using z
      · simpa only [ite_eq_right e] using z
    · unfold Hot at cold
      unfold debt at *
      split at hj <;> split <;> omega

theorem trade {r b c i j : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < c)
    (hi : 2 ≤ i) (A : Ready r b c i j a)
    (hot : Hot r b i) :
    c < a i ∧ c + 1 < j ∧ a (j - 1) < c ∧
    Ready r b c (i + 1) (j - 1) (exchange a i (j - 1)) := by
  have hj := A.count
  unfold debt at hj
  have ib : i ≤ b := by unfold Hot at hot; omega
  have R : 2 ≤ r := by unfold Hot at hot; omega
  rw [ite_eq_left ⟨R, ib⟩] at hj
  have t := A.body i hi ib
  rw [ite_eq_left hot, ite_eq_right (Nat.lt_irrefl i)] at t
  have s := A.tail (j - 1) (by omega) (by omega)
  refine ⟨t, by omega, by omega, ?_⟩
  constructor
  · simp [exchange, show 0 ≠ i by omega, show 0 ≠ j - 1 by omega, A.pivot]
  · simpa [exchange, show 1 ≠ i by omega, show 1 ≠ j - 1 by omega] using A.left
  · intro u hu hu'
    by_cases e : u = i
    · subst u
      simp only [exchange, ite_true, ite_eq_left hot, ite_eq_left (Nat.lt_succ_self i)]
      omega
    · simpa only [exchange, ite_eq_right e, ite_eq_right (show u ≠ j - 1 by omega),
        show (u < i + 1) = (u < i) by apply propext; omega] using A.body u hu hu'
  · intro u hu hu'
    simp [exchange, show u ≠ i by omega, show u ≠ j - 1 by omega, A.tail u hu (by omega)]
  · simpa [exchange, show j - 1 ≠ i by omega] using t
  · unfold Hot at hot
    unfold debt
    split <;> omega

theorem finish {r b c : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < c)
    (A : Ready r b c (c + 1) (c + 1) a) :
    Band r b b (c - 1) (exchange a 0 c) := by
  have ec := A.tail c (by omega) (by omega)
  constructor
  · simp only [exchange, ite_true]; omega
  · intro t ht ht'
    simp only [exchange, ite_eq_right (show t ≠ 0 by omega), ite_eq_right (show t ≠ c by omega)]
    by_cases e : t = 1
    · subst t
      rw [ite_eq_right (show ¬Hot r b 1 by unfold Hot; omega)]
      exact A.left
    · have z := A.body t (by omega) ht'
      rw [ite_eq_left (show t < c + 1 by omega)] at z
      split at z <;> rename_i H
      · rw [ite_eq_left H]; omega
      · rw [ite_eq_right H]; exact z
  · intro t ht ht'
    simp [exchange, show t ≠ 0 by omega, show t ≠ c by omega, A.tail t ht (by omega)]

theorem right_one {c j : Nat} {a : Keys} (hj : 1 ≤ j) (lt : a (j - 1) < c) :
    fromRight a c j = j - 1 := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [Nat.add_sub_cancel] at lt
    rw [fromRight, ite_eq_right (by omega)]
    omega

theorem sweep {r b c : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < c)
    (f : Nat) {i j : Nat} {a : Keys}
    (hi : 2 ≤ i) (hi' : i ≤ c + 1) (hf : c + 1 < i + f)
    (A : Ready r b c i j a) :
    let z := scan c f a i j
    z.cut = c ∧ z.tests = (c + 2 - i) + (j - c) ∧ Band r b b (c - 1) z.keys := by
  induction f generalizing a i j with
  | zero => omega
  | succ f ih =>
    by_cases e : i = c + 1
    · subst i
      have ej : j = c + 1 := by
        have h := A.count
        unfold debt at h
        split at h <;> omega
      subst j
      have e1 := A.stop
      have e2 := A.tail c (by omega) (by omega)
      have e3 := right_one (j := c + 1) (c := c) (a := a)
        (by omega) (by simp only [Nat.add_sub_cancel]; omega)
      simp only [scan, ite_eq_right (show ¬a (c + 1) < c by omega), e3,
        Nat.add_sub_cancel, ite_eq_left (Nat.lt_succ_self c)]
      exact ⟨trivial, by omega, finish hr hb hc A⟩
    · by_cases hot : Hot r b i
      · obtain ⟨lt, jb, q, B⟩ := trade hr hb hc hi A hot
        have jr := right_one (by omega) q
        have ib : i ≤ b := by unfold Hot at hot; omega
        obtain ⟨cut, tests, band⟩ := ih (by omega) (by omega) (by omega) B
        simp only [scan, ite_eq_right (show ¬a i < c by omega), jr,
          ite_eq_right (show ¬j - 1 < i by omega), Result.charge]
        exact ⟨cut, by omega, band⟩
      · obtain ⟨lt, B⟩ := proceed hr hb hc hi (by omega) A hot
        have hj := A.count
        obtain ⟨cut, tests, band⟩ := ih (by omega) (by omega) (by omega) B
        simp only [scan, ite_eq_left lt, Result.charge]
        exact ⟨cut, by omega, band⟩

theorem one_pass {r b w h : Nat} {a : Keys}
    (hr : 1 ≤ r) (hb : 2 * r ≤ b) (hc : b + 1 < h - r)
    (hw : (w = 1 ∧ h / 2 = b) ∨ (w = b ∧ h / 2 < b))
    (A : Band r b w h a) :
    let z := partition a h
    z.cut = h - r ∧ z.tests = h + 3 ∧ Band r b b (h - r - 1) z.keys := by
  have B := preparation hr hb hc hw A
  obtain ⟨cut, tests, band⟩ :=
    sweep hr hb hc (h + 1) (by omega) (by omega) (by omega) B
  simp only [partition, Result.charge, B.pivot]
  exact ⟨cut, by omega, band⟩

end Introselect
