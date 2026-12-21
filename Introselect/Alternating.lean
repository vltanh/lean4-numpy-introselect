module

public import Introselect.Segments

@[expose] public section

namespace Introselect

/-! The default quantile first places the minimum at index zero.
On a decreasing input the suffix then satisfies Edge. The position of
the maximum alternates between the last sample and the middle sample. -/
structure Edge (s h : Nat) (a : Keys) : Prop where
  plain : ∀ t, t < h → t ≠ h / 2 → t ≠ h / 2 - 1 → a t = s + h - 1 - t
  previous : s + h - 1 - h / 2 ≤ a (h / 2 - 1) ∧ a (h / 2 - 1) ≤ s + h - h / 2
  pair : (a h = s + h ∧ s + h - 1 - h / 2 ≤ a (h / 2) ∧ a (h / 2) ≤ s + h - h / 2) ∨
    (a (h / 2) = s + h ∧ s + h - 1 - h / 2 ≤ a h ∧ a h ≤ s + h - h / 2)

def normalize (a : Keys) (h : Nat) : Keys :=
  if a h < a (h / 2) then exchange a h (h / 2) else a

def highOut (a : Keys) (h : Nat) :=
  exchange (exchange (normalize a h) (h / 2) 1) 0 (h - 1)

structure Valley (s h : Nat) (x : Keys) : Prop where
  head : x 0 = s
  last : x (h - 2) = s + 1
  interior : ∀ t, 1 ≤ t → t < h - 2 → s + 1 < x t
  one : s + h - 1 - h / 2 ≤ x 1 ∧ x 1 ≤ s + h - h / 2
  middle : s + h - 1 - h / 2 ≤ x (h / 2 - 1) ∧ x (h / 2 - 1) ≤ s + h - h / 2
  peak : x (h / 2) = s + h - 2
  plain : ∀ t, 2 ≤ t → t < h - 2 → t ≠ h / 2 → t ≠ h / 2 - 1 → x t = s + h - 1 - t

theorem high_pass {s h : Nat} {a : Keys} (size : 12 ≤ h) (A : Edge s h a) :
    partition a h = ⟨h - 1, highOut a h, h + 3⟩ ∧ Valley s h (highOut a h) := by
  let y := normalize a h
  have ca := A.pair
  have endpoints : y h = s + h ∧ s + h - 1 - h / 2 ≤ y (h / 2) ∧ y (h / 2) ≤ s + h - h / 2 := by
    unfold y normalize
    split
    · simp only [exchange, ite_true, ite_eq_right (show h / 2 ≠ h by omega)]; omega
    · omega
  obtain ⟨top, cen1, cen2⟩ := endpoints
  have keep (t : Nat) (ht : t < h) (ne : t ≠ h / 2) : y t = a t := by
    unfold y normalize
    split <;> simp [exchange, ne, show t ≠ h by omega]
  have y0 : y 0 = s + h - 1 := by
    rw [keep _ (by omega) (by omega), A.plain _ (by omega) (by omega) (by omega)]; omega
  have prev := A.previous
  have body (t : Nat) (tl : 1 ≤ t) (tr : t < h) : y t < y 0 := by
    by_cases e : t = h / 2
    · subst t; omega
    · rw [keep t tr e]
      by_cases f : t = h / 2 - 1
      · subst t; omega
      · rw [A.plain t tr e f]; omega
  have same : prepare a h = prepare y h := by
    have norm : normalize y h = y := by unfold normalize; rw [ite_eq_right (by omega)]
    change (let x := normalize a h; let u := if x h < x 0 then exchange x h 0 else x
            let v := if u 0 < u (h / 2) then exchange u 0 (h / 2) else u
            exchange v (h / 2) 1) =
           (let x := normalize y h; let u := if x h < x 0 then exchange x h 0 else x
            let v := if u 0 < u (h / 2) then exchange u 0 (h / 2) else u
            exchange v (h / 2) 1)
    rw [norm]
  have res : partition a h = partition y h := by simp only [partition, same]
  constructor
  · rw [res]
    apply clear_cut (by omega) (by omega) (by omega)
    · intro t l r; exact body t l (by omega)
    · intro t l r; rw [show t = h by omega]; omega
  let x := highOut a h
  have mid (t : Nat) (tl : 1 ≤ t) (tr : t < h - 1) :
      x t = if t = h / 2 then s + h - 2 else if t = 1 then y (h / 2) else a t := by
    have y1 : y 1 = s + h - 2 := by
      rw [keep _ (by omega) (by omega), A.plain _ (by omega) (by omega) (by omega)]; omega
    change exchange (exchange y (h / 2) 1) 0 (h - 1) t = _
    simp only [exchange, ite_eq_right (show t ≠ 0 by omega),
      ite_eq_right (show t ≠ h - 1 by omega), y1]
    split
    · rfl
    · rename_i e; rw [keep t (by omega) e]
  change Valley _ _ x
  constructor
  · change exchange (exchange y (h / 2) 1) 0 (h - 1) 0 = s
    simp only [exchange, ite_true, ite_eq_right (show h - 1 ≠ h / 2 by omega),
      ite_eq_right (show h - 1 ≠ 1 by omega)]
    rw [keep _ (by omega) (by omega), A.plain _ (by omega) (by omega) (by omega)]; omega
  · rw [mid _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      A.plain _ (by omega) (by omega) (by omega)]; omega
  · intro t tl tr
    rw [mid _ tl (by omega)]
    by_cases e : t = h / 2 - 1
    · subst t; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · split
      · omega
      · rename_i ne
        rw [A.plain _ (by omega) ne e]
        split <;> omega
  · rw [mid _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left rfl]; omega
  · rw [mid _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact prev
  · rw [mid _ (by omega) (by omega), ite_eq_left rfl]
  · intro t tl tr ne ne'
    rw [mid _ (by omega) (by omega), ite_eq_right ne, ite_eq_right (by omega),
      A.plain t (by omega) ne ne']


def lowOut (x : Keys) (h : Nat) :=
  exchange (exchange (exchange (exchange x (h - 2) (h / 2 - 1)) 0 (h / 2 - 1)) (h / 2 - 1) 1) 0 1

theorem low_pass {s h : Nat} {x : Keys} (size : 12 ≤ h) (V : Valley s h x) :
    partition x (h - 2) = ⟨1, lowOut x h, h + 1⟩ ∧
      Edge (s + 2) (h - 4) (fun i => lowOut x h (i + 1 + 1)) := by
  let m := h / 2 - 1
  let y := exchange (exchange (exchange x (h - 2) m) 0 m) m 1
  have ml : 4 ≤ m := by unfold m; omega
  have mu : m < h - 3 := by unfold m; omega
  have xm := V.interior m (by omega) (by omega)
  have x0 := V.head
  have xh := V.last
  have prep : prepare x (h - 2) = y := by
    simp only [prepare, show (h - 2) / 2 = m by unfold m; omega,
      ite_eq_left (show x (h - 2) < x m by omega)]
    have e : exchange x (h - 2) m (h - 2) = x m := by simp [exchange]
    have e' : exchange x (h - 2) m 0 = s := by
      simp [exchange, show 0 ≠ h - 2 by omega, show 0 ≠ m by omega, x0]
    have e'' : exchange x (h - 2) m m = s + 1 := by simp [exchange, show m ≠ h - 2 by omega, xh]
    simp only [e, e', e'', ite_eq_right (show ¬x m < s by omega), ite_eq_left (Nat.lt_succ_self s)]
    rfl
  have y0 : y 0 = s + 1 := by
    simp [y, exchange, show 0 ≠ m by omega, show m ≠ h - 2 by omega, xh]
  have y1 : y 1 = s := by
    simp [y, exchange, show 1 ≠ m by omega, show m ≠ 0 by omega,
      show 0 ≠ m by omega, show 0 ≠ h - 2 by omega, x0]
  have hi (t : Nat) (tl : 1 < t) (tr : t < h - 2) : s + 1 < y t := by
    by_cases eq : t = m
    · subst t
      simpa [y, exchange, show 1 ≠ m by omega, show 1 ≠ h - 2 by omega] using
        V.interior 1 (by omega) (by omega)
    · simpa [y, exchange, eq, show t ≠ 0 by omega, show t ≠ 1 by omega,
        show t ≠ h - 2 by omega] using V.interior t (by omega) tr
  constructor
  · simp only [partition, prep]
    rw [y0, cross (s + 1) y (q := 1) (by omega) (by omega) (by omega)
      (by omega) (by intros; omega) (hi _ (by omega) (by omega)) hi]
    simp only [Result.charge, lowOut, y, m]
    congr 1
    omega
  let b : Keys := fun i => lowOut x h (i + 1 + 1)
  have regular (i : Nat) (lt : i < h - 4) (ne : i + 1 + 1 ≠ m) : b i = x (i + 1 + 1) := by
    change exchange y 0 1 (i + 1 + 1) = _
    simp [y, exchange, ne, show i + 1 + 1 ≠ h - 2 by omega]
  have em : (h - 4) / 2 = m - 1 := by unfold m; omega
  have mm : m = h / 2 - 1 := rfl
  change Edge _ _ b
  constructor
  · intro t lt ne ne'
    rw [regular t lt (by omega), V.plain _ (by omega) (by omega) (by omega) (by omega)]
    omega
  · have prev : b ((h - 4) / 2 - 1) = x 1 := by
      change exchange y 0 1 _ = _
      rw [show (h - 4) / 2 - 1 + 1 + 1 = m by omega]
      simp [y, exchange, show m ≠ 0 by omega, show m ≠ 1 by omega, show 1 ≠ m by omega,
        show 1 ≠ h - 2 by omega]
    rw [prev]
    have := V.one
    omega
  · have top : b (h - 4) = x (h / 2 - 1) := by
      change exchange y 0 1 _ = _
      rw [show h - 4 + 1 + 1 = h - 2 by omega]
      simp [y, exchange, show h - 2 ≠ 0 by omega, show h - 2 ≠ 1 by omega,
        show h - 2 ≠ h / 2 - 1 by omega, mm]
    rw [top, regular _ (by omega) (by omega), show (h - 4) / 2 + 1 + 1 = h / 2 by omega, V.peak]
    have := V.middle
    right
    omega

/-- Even budget 2m. Every certified pair removes two high and two low keys. -/
theorem alternating_cost {s h k : Nat} {a : Keys} (m : Nat)
    (room : 4 * m + 8 ≤ h) (kl : 2 * m ≤ k) (ku : k + 2 * m ≤ h)
    (A : Edge s h a) : work (2 * m) a h k = prefixCost 1 (2 * m) h := by
  induction m generalizing s h k a with
  | zero => rfl
  | succ m ih =>
    obtain ⟨e, V⟩ := high_pass (by omega) A
    obtain ⟨l, E⟩ := low_pass (by omega) V
    have next := ih (k := k - 1 - 1) (by omega) (by omega) (by omega) E
    rw [Nat.mul_succ, work, ite_eq_right (by omega), e]
    simp only [ite_eq_right (show h - 1 ≠ k by omega), ite_eq_left (show k < h - 1 by omega),
      show h - 1 - 1 = h - 2 by omega, Nat.min_eq_right (show h - 2 ≤ h by omega)]
    rw [work, ite_eq_right (by omega), l]
    simp only [ite_eq_right (show 1 ≠ k by omega), ite_eq_right (show ¬k < 1 by omega),
      show h - 2 - 1 - 1 = h - 4 by omega]
    rw [next, prefixCost, prefixCost]
    rw [show h - 1 - 1 = h - 2 by omega, show h - 2 - 1 - 1 = h - 4 by omega]
    omega

theorem least_reverse (n i : Nat) (hi : i < n) :
    leastIndex (reverseRanks n) i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [leastIndex, ih (by omega), reverseRanks]
    rw [ite_eq_left (by omega)]

theorem suffix_edge {n : Nat} (hn : 14 ≤ n) :
    Edge 1 (n - 2) (suffix (reverseRanks n) n) := by
  have entry (t : Nat) (ht : t < n - 2) :
      suffix (reverseRanks n) n t = n - 2 - t := by
    simp only [suffix, least_reverse n (n - 1) (by omega), exchange,
      ite_eq_right (show t + 1 ≠ 0 by omega), ite_eq_right (show t + 1 ≠ n - 1 by omega), reverseRanks]
    omega
  constructor
  · intro t ht _ _; rw [entry t ht]; omega
  · rw [entry _ (by omega)]; omega
  · left
    have e : suffix (reverseRanks n) n (n - 2) = n - 1 := by
      simp only [suffix, least_reverse n (n - 1) (by omega), exchange,
        ite_eq_right (show n - 2 + 1 ≠ 0 by omega), ite_eq_left (show n - 2 + 1 = n - 1 by omega),
          reverseRanks]
      omega
    rw [e, entry _ (by omega)]; omega

theorem descending_quantile (n k : Nat) (size : 4 * n.log2 + 10 ≤ n)
    (lo : budget n + 1 ≤ k) (hi : k + budget n + 1 ≤ n) :
    quantilePrefix n k (reverseRanks n) = n - 1 + budget n * (n + 2 - budget n) := by
  have hn : 14 ≤ n := by
    by_cases sm : n < 4
    · omega
    · have := (Nat.le_log2 (n := n) (k := 2) (by omega)).2 (by omega)
      omega
  unfold quantilePrefix
  change n - 1 + work (2 * n.log2) _ _ (k - 1) = _
  rw [alternating_cost (k := k - 1) n.log2 (by omega) (by unfold budget at lo; omega)
    (by unfold budget at hi; omega) (suffix_edge hn)]
  change n - 1 + prefixCost 1 (budget n) (n - 2) = _
  have id := prefix_identity 1 (budget n) (n - 2) (by unfold budget; omega)
  have lower : 1 ≤ budget n := by
    have := (Nat.le_log2 (n := n) (k := 1) (by omega)).2 (by omega)
    unfold budget; omega
  have eq : n - 2 + 3 = (n + 2 - budget n) + (budget n - 1) := by omega
  rw [eq, Nat.mul_add (2 * budget n), Nat.mul_assoc 2 (budget n) (n + 2 - budget n),
    Nat.mul_assoc 2 (budget n) (budget n - 1),
    Nat.mul_comm (budget n * (budget n - 1)) (1 + 1)] at id
  omega

end Introselect
