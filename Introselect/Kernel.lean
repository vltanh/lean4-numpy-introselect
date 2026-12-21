module

public import Introselect.Defs

@[expose] public section

namespace Introselect

theorem right_le (a : Keys) (p j : Nat) : fromRight a p j ≤ j := by
  induction j with
  | zero => simp [fromRight]
  | succ j ih => rw [fromRight]; split <;> omega

theorem scan_cap (p f : Nat) (a : Keys) (i j : Nat) :
    (scan p f a i j).tests ≤ f + j := by
  induction f generalizing a i j with
  | zero => simp [scan]
  | succ f ih =>
    rw [scan]
    split
    · simp only [Result.charge]
      have := ih a (i + 1) j
      omega
    · simp only
      split
      · simp only
        omega
      · simp only [Result.charge]
        have h1 := ih (exchange a i (fromRight a p j)) (i + 1) (fromRight a p j)
        have h2 := right_le a p j
        omega

theorem work_cap (d : Nat) (a : Keys) (h k : Nat) :
    work d a h k ≤ d * (2 * h + 4) := by
  induction d generalizing a h k with
  | zero => simp [work]
  | succ d ih =>
    have hp : (partition a h).tests ≤ 2 * h + 4 := by
      simp only [partition, Result.charge]
      have := scan_cap (prepare a h 0) (h + 1) (prepare a h) 2 h
      omega
    rw [work, Nat.succ_mul]
    split
    · omega
    · simp only
      split
      · omega
      · split
        · have h1 := ih (partition a h).keys (min h ((partition a h).cut - 1)) k
          have h2 := Nat.mul_le_mul_left d
            (show 2 * min h ((partition a h).cut - 1) + 4 ≤ 2 * h + 4 by omega)
          omega
        · let z := partition a h
          have h1 := ih (fun i => z.keys (i + z.cut + 1)) (h - z.cut - 1) (k - z.cut - 1)
          have h2 := Nat.mul_le_mul_left d (show 2 * (h - z.cut - 1) + 4 ≤ 2 * h + 4 by omega)
          dsimp [z] at *
          omega

end Introselect
