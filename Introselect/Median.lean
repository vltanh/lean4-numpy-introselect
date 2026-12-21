module

public import Introselect.Alternating
public import Introselect.Average

@[expose] public section

namespace Introselect

/-- The median has no preliminary minimum scan. At each exchange
the next smaller rank is installed at its final left-side position. -/
structure Flip (m h i j : Nat) (a : Keys) : Prop where
  sum : i + j = h + 2
  done : ∀ t, 1 ≤ t → t < i → a t = t - 1
  large : ∀ t, i ≤ t → t ≤ h / 2 → m < a t
  small : ∀ t, h / 2 < t → t < j → a t = h - t
  stop : m < a j

theorem flip_scan {m h : Nat} (size : 8 ≤ m) (half : h = 2 * m ∨ h = 2 * m - 1)
    (f : Nat) {a : Keys} {i j : Nat} (start : 2 ≤ i) (stop : i ≤ h / 2 + 1)
    (room : m + 1 < i + f) (F : Flip m h i j a) :
    let z := scan m f a i j
    z.cut = m ∧ z.tests = (m + 2 - i) + (j - m) ∧
    z.keys 0 = m - 1 ∧ ∀ t, 1 ≤ t → t < m → z.keys t = t - 1 := by
  induction f generalizing a i j with
  | zero => omega
  | succ f ih =>
    have sum := F.sum
    by_cases fin : i = h / 2 + 1
    · have jv : j = m + 1 := by omega
      have um : a m = m - 1 := by
        by_cases e : m < i
        · exact F.done _ (by omega) e
        · rw [F.small _ (by omega) (by omega)]; omega
      have ul : ∀ t, i ≤ t → t ≤ m → a t < m := by
        intro t ht ht'; rw [show t = m by omega, um]; omega
      have st := F.stop
      rw [cross m a (q := m) (by omega) room (by omega) (by omega) ul
        (by rw [← jv]; exact st) (by intros; omega)]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simpa [exchange] using um
      · intro t ht ht'
        simp [exchange, show t ≠ 0 by omega, show t ≠ m by omega, F.done t ht (by omega)]
    · have pivot := F.large i (by omega) (by omega)
      have right := F.small (j - 1) (by omega) (by omega)
      have back := right_one (c := m) (a := a) (j := j) (by omega) (by omega)
      have B : Flip m h (i + 1) (j - 1) (exchange a i (j - 1)) := by
        constructor
        · omega
        · intro t ht ht'
          by_cases e : t = i
          · subst t; simp only [exchange, ite_true]; omega
          · simp [exchange, e, show t ≠ j - 1 by omega, F.done t ht (by omega)]
        · intro t ht ht'
          simpa [exchange, show t ≠ i by omega, show t ≠ j - 1 by omega] using
            F.large t (by omega) ht'
        · intro t ht ht'
          simp [exchange, show t ≠ i by omega, show t ≠ j - 1 by omega, F.small t ht (by omega)]
        · simpa [exchange, show j - 1 ≠ i by omega] using pivot
      obtain ⟨cut, tests, head, done⟩ := ih (by omega) (by omega) (by omega) B
      rw [scan, ite_eq_right (by omega)]
      simp only [back, ite_eq_right (show ¬j - 1 < i by omega), Result.charge]
      exact ⟨cut, by omega, head, done⟩

theorem flip_partition {m h : Nat} (size : 8 ≤ m) (half : h = 2 * m ∨ h = 2 * m - 1) :
    let z := partition (reverseRanks (h + 1)) h
    z.cut = m ∧ z.tests = h + 3 ∧ z.keys 0 = m - 1 ∧
    ∀ t, 1 ≤ t → t < m → z.keys t = t - 1 := by
  let a := reverseRanks (h + 1)
  have rank (t : Nat) : a t = h - t := by simp [a, reverseRanks]
  let u := prepare a h
  have prep : u = exchange (exchange (exchange a h (h / 2)) h 0) (h / 2) 1 := by
    have mx : exchange a h (h / 2) h = m := by simp [exchange, rank]; omega
    have mn : exchange a h (h / 2) 0 = h := by
      simp [exchange, show 0 ≠ h by omega, show 0 ≠ h / 2 by omega, rank]
    have me : exchange (exchange a h (h / 2)) h 0 (h / 2) = 0 := by
      simp [exchange, show h / 2 ≠ h by omega, show h / 2 ≠ 0 by omega, rank]
    have mh : exchange (exchange a h (h / 2)) h 0 0 = m := by
      simp only [exchange, ite_eq_right (show 0 ≠ h by omega), ite_true, rank]; omega
    have lo : a h < a (h / 2) := by rw [rank, rank]; omega
    simp only [u, prepare, ite_eq_left lo, mx, mn, ite_eq_left (show m < h by omega), me, mh,
      ite_eq_right (show ¬m < 0 by omega)]
  have piv : u 0 = m := by
    simp [prep, exchange, show 0 ≠ h / 2 by omega, show 0 ≠ h by omega, rank]; omega
  have F : Flip m h 2 h u := by
    constructor
    · omega
    · intro t ht ht'
      rw [show t = 1 by omega]
      simp [prep, exchange, show 1 ≠ h / 2 by omega, show h / 2 ≠ h by omega,
        show h / 2 ≠ 0 by omega, rank]
    · intro t ht ht'
      by_cases eq : t = h / 2
      · subst t
        simp [prep, exchange, show 1 ≠ h by omega, show 1 ≠ h / 2 by omega, rank]; omega
      · simp [prep, exchange, eq, show t ≠ 0 by omega, show t ≠ 1 by omega,
          show t ≠ h by omega, rank]; omega
    · intro t ht ht'
      simp [prep, exchange, show t ≠ h / 2 by omega, show t ≠ 0 by omega, show t ≠ 1 by omega,
        show t ≠ h by omega, rank]
    · simp [prep, exchange, show h ≠ h / 2 by omega, show h ≠ 1 by omega,
        show 0 ≠ h by omega, show 0 ≠ h / 2 by omega, rank]; omega
  obtain ⟨cut, tests, head, done⟩ := flip_scan size half (h + 1) (by omega) (by omega) (by omega) F
  change (scan (u 0) (h + 1) u 2 h).cut = _ ∧
    (scan (u 0) (h + 1) u 2 h).tests + 3 = _ ∧ _
  simp only [partition, Result.charge]
  unfold u a at *
  rw [piv]
  exact ⟨cut, by omega, head, done⟩

theorem descending_median (n : Nat) (size : 16 ≤ n) :
    medianPrefix n (reverseRanks n) =
      n + 2 + (if n % 2 = 0 then n / 2 + 2 else 0) := by
  let h := n - 1
  let m := n / 2
  have hs : h = 2 * m ∨ h = 2 * m - 1 := by unfold h m; omega
  have ms : 8 ≤ m := by unfold m; omega
  have parity : h = 2 * m ↔ n % 2 ≠ 0 := by unfold h m; omega
  have size' : n = h + 1 := by unfold h; omega
  obtain ⟨cut, tests, head, done⟩ := flip_partition ms hs
  have hD : 2 ≤ budget n := by
    have := (Nat.le_log2 (n := n) (k := 1) (by omega)).2 (by omega)
    unfold budget; omega
  obtain ⟨d, D⟩ : ∃ d, budget n = d + 1 + 1 := ⟨budget n - 2, by omega⟩
  change work (budget n) (reverseRanks n) h (h / 2) = _
  rw [D, show reverseRanks n = reverseRanks (h + 1) by rw [← size'], work, ite_eq_right (by omega)]
  let x := (partition (reverseRanks (h + 1)) h).keys
  simp only [cut, tests]
  by_cases even : n % 2 = 0
  · have B : Band 1 ((m - 1) / 2) 1 (m - 1) x := by
      constructor
      · change _ < (partition (reverseRanks (h + 1)) h).keys 0
        omega
      · intro t ht ht'
        rw [ite_eq_right (show ¬Hot 1 1 t by unfold Hot; omega)]
        have eq : x t = t - 1 := done t ht (by omega)
        omega
      · intro t ht ht'; exact done _ (by omega) (by omega)
    obtain ⟨cut', test', _⟩ :=
      one_pass (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) B
    rw [ite_eq_right (show m ≠ h / 2 by omega), ite_eq_left (show h / 2 < m by omega),
        Nat.min_eq_right (show m - 1 ≤ h by omega), ite_eq_left even]
    change h + 3 + work (d + 1) x (m - 1) (h / 2) = _
    rw [work, ite_eq_right (by omega)]
    simp only [cut', test', ite_eq_right (show m - 1 - 1 ≠ h / 2 by omega),
      ite_eq_right (show ¬h / 2 < m - 1 - 1 by omega), show m - 1 - (m - 1 - 1) - 1 = 0 by omega]
    have end0 (f : Nat) (y : Keys) (k : Nat) : work f y 0 k = 0 := by
      cases f <;> simp [work]
    rw [end0]
    unfold m h; omega
  · rw [ite_eq_left (show m = h / 2 by omega), ite_eq_right even]
    omega

/-- A separation on exactly the same rank array for every n ≥ 4096.
We count the first rank path, including the quantile's preliminary scan. -/
theorem median_vs_quantile (n : Nat) (size : 4096 ≤ n) :
    medianPrefix n (reverseRanks n) ≤ 2 * n ∧
    n * n.log2 ≤ quantilePrefix n ((n - 1) / 2) (reverseRanks n) := by
  obtain ⟨fit, lower⟩ := room_for_budget size
  constructor
  · rw [descending_median n (by omega)]
    split <;> omega
  · rw [descending_quantile n _ (by unfold budget at fit; omega)
      (by omega) (by omega)]
    have bound : n ≤ 2 * (n + 2 - budget n) := by omega
    have e := Nat.mul_le_mul_right n.log2 bound
    rw [Nat.mul_assoc, Nat.mul_comm (n + 2 - budget n), ← Nat.mul_assoc] at e
    unfold budget at *
    omega

end Introselect
