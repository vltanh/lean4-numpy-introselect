module

public import Introselect.Mirror

@[expose] public section

namespace Introselect

def firstKeys (a : Keys) (h r : Nat) :=
  exchange (exchange a (h / 2) 1) 0 (r - 1)

def secondKeys (x : Keys) (v p : Nat) :=
  exchange (exchange (exchange (exchange x (p + v - 2) (v - 1)) 0 (v - 1)) (v - 1) 1) 0 1

def dropKeys (x : Keys) (q : Nat) : Keys := fun i => x (i + q + 1)

theorem first_pass {a : Keys} {h v p : Nat}
    (L : Limits p v (h / 2 - 2)) (rh : p + v ≤ h) (A : Runway (p + v) h a) :
    partition a h = ⟨p + v - 1, firstKeys a h (p + v), h + 3⟩ := by
  obtain ⟨sz, h1, h2, el, er⟩ := L
  have h0 := A.initial 0 (by omega)
  apply clear_cut (by omega) (by omega) (by omega)
  · intro t ht t'; have := A.initial t (by omega); omega
  · intro t ht t'; have := A.rest t (by omega) t'; omega

theorem second_pass {x : Keys} {p v : Nat}
    (sz : 20 ≤ v) (h1 : v ≤ p) (h2 : p ≤ v + 1)
    (x0 : x 0 = 0) (xm : x (v - 1) = p) (xh : x (p + v - 2) = 1)
    (body : ∀ t, 1 ≤ t → t < p + v - 2 → 1 < x t) :
    partition x (p + v - 2) = ⟨1, secondKeys x v p, p + v + 1⟩ := by
  let y := exchange (exchange (exchange x (p + v - 2) (v - 1)) 0 (v - 1)) (v - 1) 1
  have prep : prepare x (p + v - 2) = y := by
    simp only [prepare, show (p + v - 2) / 2 = v - 1 by omega,
      ite_eq_left (show x (p + v - 2) < x (v - 1) by omega)]
    have e : exchange x (p + v - 2) (v - 1) (p + v - 2) = p := by simp [exchange, xm]
    have e' : exchange x (p + v - 2) (v - 1) 0 = 0 := by
      simp [exchange, show 0 ≠ p + v - 2 by omega, show 0 ≠ v - 1 by omega, x0]
    have e'' : exchange x (p + v - 2) (v - 1) (v - 1) = 1 := by
      simp [exchange, show v - 1 ≠ p + v - 2 by omega, xh]
    simp only [e, e', e'', ite_eq_right (show ¬p < 0 by omega),
      ite_eq_left (show (0 : Nat) < 1 by omega)]
    rfl
  have y0 : y 0 = 1 := by
    simp [y, exchange, show 0 ≠ v - 1 by omega, show v - 1 ≠ p + v - 2 by omega, xh]
  have y1 : y 1 = 0 := by
    simp [y, exchange, show 1 ≠ v - 1 by omega, show v - 1 ≠ 0 by omega,
      show 0 ≠ v - 1 by omega, show 0 ≠ p + v - 2 by omega, x0]
  have hi (t : Nat) (tl : 1 < t) (tr : t < p + v - 2) : 1 < y t := by
    by_cases eq : t = v - 1
    · subst t
      simpa [y, exchange, show 1 ≠ v - 1 by omega, show 1 ≠ p + v - 2 by omega] using
        body 1 (by omega) (by omega)
    · simpa [y, exchange, eq, show t ≠ 0 by omega, show t ≠ 1 by omega,
        show t ≠ p + v - 2 by omega] using body t (by omega) tr
  simp only [partition, prep]
  rw [y0, cross 1 y (q := 1) (by omega) (by omega) (by omega)
    (by omega) (by intros; omega) (hi _ (by omega) (by omega)) hi]
  simp only [Result.charge, secondKeys, y]
  congr 1
  omega

def entry (a : Keys) (h p v : Nat) :=
  dropKeys (secondKeys (firstKeys a h (p + v)) v p) 1

theorem first_two {a : Keys} {h v p : Nat}
    (L : Limits p v (h / 2 - 2)) (A : Runway (p + v) h a) :
    let x := firstKeys a h (p + v)
    partition x (p + v - 2) = ⟨1, secondKeys x v p, p + v + 1⟩ := by
  obtain ⟨sz, h1, h2, el, er⟩ := L
  let x := firstKeys a h (p + v)
  have inner (t : Nat) (lt : 1 ≤ t) (rt : t < p + v - 1) :
      x t = if t = h / 2 then p + v - 2 else if t = 1 then p + v - 1 - h / 2 else p + v - 1 - t := by
    simp only [x, firstKeys, exchange, ite_eq_right (show t ≠ 0 by omega),
      ite_eq_right (show t ≠ p + v - 1 by omega),
      A.initial 1 (by omega), A.initial (h / 2) (by omega), A.initial t (by omega),
      show p + v - 1 - 1 = p + v - 2 by omega]
  apply second_pass sz h1 h2
  · simp [firstKeys, exchange, show p + v - 1 ≠ h / 2 by omega, show p + v - 1 ≠ 1 by omega,
      A.initial (p + v - 1) (by omega)]
  · change x _ = _
    rw [inner _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · change x _ = _
    rw [inner _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · intro t ht ht'
    change 1 < x t
    rw [inner t ht (by omega)]
    split <;> (try split) <;> omega

theorem entry_values {a : Keys} {h v p : Nat}
    (L : Limits p v (h / 2 - 2)) (A : Runway (p + v) h a) (t : Nat) (ht : t ≤ p + v - 4) :
    entry a h p v t =
      if t = p + v - 4 then p else if t = v - 3 then p + v - 1 - h / 2
      else if t = h / 2 - 2 then p + v - 2 else p + v - 3 - t := by
  obtain ⟨sz, h1, h2, el, er⟩ := L
  let x := firstKeys a h (p + v)
  have inner (s : Nat) (lt : 1 ≤ s) (rt : s < p + v - 1) :
      x s = if s = h / 2 then p + v - 2 else if s = 1 then p + v - 1 - h / 2 else p + v - 1 - s := by
    simp only [x, firstKeys, exchange, ite_eq_right (show s ≠ 0 by omega),
      ite_eq_right (show s ≠ p + v - 1 by omega),
      A.initial 1 (by omega), A.initial (h / 2) (by omega), A.initial s (by omega),
      show p + v - 1 - 1 = p + v - 2 by omega]
  change secondKeys x v p (t + 1 + 1) = _
  by_cases top : t = p + v - 4
  · subst t
    simp only [show p + v - 4 + 1 + 1 = p + v - 2 by omega, secondKeys, exchange,
      ite_eq_right (show p + v - 2 ≠ 0 by omega), ite_eq_right (show p + v - 2 ≠ 1 by omega),
      ite_eq_right (show p + v - 2 ≠ v - 1 by omega), ite_true, inner (v - 1) (by omega) (by omega),
      ite_eq_right (show v - 1 ≠ h / 2 by omega), ite_eq_right (show v - 1 ≠ 1 by omega)]
    omega
  · by_cases other : t = v - 3
    · subst t
      simp [show v - 3 + 1 + 1 = v - 1 by omega, secondKeys, exchange, show v - 1 ≠ 0 by omega,
        show v - 1 ≠ 1 by omega, show 1 ≠ v - 1 by omega, show 1 ≠ p + v - 2 by omega,
        inner 1 (by omega) (by omega), show 1 ≠ h / 2 by omega, top]
    · simp only [secondKeys, exchange, ite_eq_right (show t + 1 + 1 ≠ 0 by omega),
        ite_eq_right (show t + 1 + 1 ≠ 1 by omega), ite_eq_right (show t + 1 + 1 ≠ v - 1 by omega),
        ite_eq_right (show t + 1 + 1 ≠ p + v - 2 by omega), inner (t + 1 + 1) (by omega) (by omega),
        ite_eq_right top, ite_eq_right other]
      split <;> split <;> omega

theorem third_ready {a : Keys} {h v p : Nat}
    (L : Limits p v (h / 2 - 2)) (A : Runway (p + v) h a) :
    let u := prepare (entry a h p v) (p + v - 4)
    u 0 = p ∧ Mirror p v (h / 2 - 2) 2 (p + v - 4) u := by
  have data := entry_values L A
  obtain ⟨sz, h1, h2, el, er⟩ := L
  let y := entry a h p v
  have regular (t : Nat) (ht : t < v - 3) : y t = p + v - 3 - t := by
    rw [show y t = _ from data t (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have y0 : y 0 = p + v - 3 := by simpa using regular 0 (by omega)
  have y1 : y 1 = p + v - 4 := by rw [regular 1 (by omega)]; omega
  have ym : y (v - 2) = p - 1 := by
    rw [show y _ = _ from data (v - 2) (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  have yh : y (p + v - 4) = p := by simpa only [ite_true] using data (p + v - 4) (by omega)
  have prep : prepare y (p + v - 4) = exchange (exchange y (p + v - 4) 0) (v - 2) 1 := by
    simp only [prepare, show (p + v - 4) / 2 = v - 2 by omega,
      ite_eq_right (show ¬y (p + v - 4) < y (v - 2) by omega),
      ite_eq_left (show y (p + v - 4) < y 0 by omega)]
    have em : exchange y (p + v - 4) 0 (v - 2) = y (v - 2) := by
      simp [exchange, show v - 2 ≠ p + v - 4 by omega, show v - 2 ≠ 0 by omega]
    have e0 : exchange y (p + v - 4) 0 0 = p := by simp [exchange, show 0 ≠ p + v - 4 by omega, yh]
    rw [e0, em, ite_eq_right (by omega)]
  let u := prepare y (p + v - 4)
  have keep (t : Nat) (l : 2 ≤ t) (r : t < p + v - 4) (ne : t ≠ v - 2) : u t = y t := by
    simp [u, prep, exchange, ne, show t ≠ 1 by omega, show t ≠ p + v - 4 by omega, show t ≠ 0 by omega]
  change u 0 = p ∧ Mirror _ _ _ _ _ u
  constructor
  · simp [u, prep, exchange, show 0 ≠ v - 2 by omega, show 0 ≠ p + v - 4 by omega, yh]
  constructor
  · intro t ht ht'; rw [keep t ht (by omega) (by omega), regular t ht']
  · rw [keep _ (by omega) (by omega) (by omega), show y _ = _ from data (v - 3) (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]; omega
  · simp [u, prep, exchange, show 1 ≠ p + v - 4 by omega, y1]
  · intro t lt rt ne
    rw [keep _ (by omega) rt (by omega), show y _ = _ from data t (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right ne]
    omega
  · rw [keep _ (by omega) (by omega) (by omega), show y _ = _ from data (h / 2 - 2) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · intro t ht ht'; have eq : t = p + v - 4 := by omega
    subst t
    simp [u, prep, exchange, target, show p + v - 4 ≠ v - 2 by omega, show p + v - 4 ≠ 1 by omega,
      show p + v - 4 ≠ p - 1 by omega, show p + v - 4 ≠ h / 2 - 2 by omega, y0]
  · rw [ite_eq_left (by omega)]; omega

end Introselect
