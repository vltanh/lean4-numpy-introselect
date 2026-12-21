import Std

/-!
A model of the generic median-of-three phase on distinct natural ranks.
Intervals are zero-based with inclusive high index h.  Only the active
prefix is read on the runs we prove. The branch going right is included.
The value returned at depth exhaustion is zero: we count the work already
performed before a possible change of pivot policy.
-/
namespace Introselect

abbrev Keys := Nat → Nat

def exchange (a : Keys) (i j : Nat) : Keys :=
  fun t => if t = i then a j else if t = j then a i else a t

/-- The three comparisons and sentinel exchange in median3_swap_. -/
def prepare (a : Keys) (h : Nat) : Keys :=
  let m := h / 2
  let x := if a h < a m then exchange a h m else a
  let y := if x h < x 0 then exchange x h 0 else x
  let z := if y 0 < y m then exchange y 0 m else y
  exchange z m 1

/-- Scan right to left from j-1. Fuel is the number of available positions. -/
def fromRight (a : Keys) (p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if p < a j then fromRight a p j else j

structure Result where
  cut : Nat
  keys : Keys
  tests : Nat

def Result.charge (z : Result) (t : Nat) : Result := { z with tests := z.tests + t }

/-- The left pointer next reads i and the right pointer next reads j-1.
Advance the left pointer at each recursive call, including after a swap.
Fuel makes the function total even on inputs without sentinels.
Each left test costs 1, each right scan from j-1 through q costs j-q. -/
def scan (p : Nat) : Nat → Keys → Nat → Nat → Result
  | 0, a, _, _ => ⟨0, a, 0⟩
  | fuel+1, a, i, j =>
    if a i < p then (scan p fuel a (i+1) j).charge 1
    else
      let q := fromRight a p j
      if q < i then ⟨q, exchange a 0 q, 1+(j-q)⟩
      else (scan p fuel (exchange a i q) (i+1) q).charge (1+(j-q))

def partition (a : Keys) (h : Nat) : Result :=
  let z := prepare a h
  (scan (z 0) (h+1) z 2 h).charge 3

/-- The ordinary phase. The last one or two keys and the fallback are free
in this lower-bound model. The min guard is redundant on valid cuts. -/
def work : Nat → Keys → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | d+1, a, h, k =>
    if h < 2 then 0 else
    let z := partition a h
    z.tests + if z.cut = k then 0
      else if k < z.cut then work d z.keys (min h (z.cut-1)) k
      else work d (fun i => z.keys (i+z.cut+1)) (h-z.cut-1) (k-z.cut-1)

theorem right_le (a : Keys) (p j : Nat) : fromRight a p j ≤ j := by
  induction j with
  | zero => simp [fromRight]
  | succ j ih => rw [fromRight]; split <;> omega

theorem scan_cap (p f : Nat) (a : Keys) (i j : Nat) :
    (scan p f a i j).tests ≤ f+j := by
  induction f generalizing a i j with
  | zero => simp [scan]
  | succ f ih =>
    rw [scan]
    split
    · simp only [Result.charge]
      have := ih a (i+1) j
      omega
    · simp only
      split
      · simp only
        omega
      · simp only [Result.charge]
        have h1 := ih (exchange a i (fromRight a p j)) (i+1) (fromRight a p j)
        have h2 := right_le a p j
        omega

theorem work_cap (d : Nat) (a : Keys) (h k : Nat) :
    work d a h k ≤ d * (2*h+4) := by
  induction d generalizing a h k with
  | zero => simp [work]
  | succ d ih =>
    have hp : (partition a h).tests ≤ 2*h+4 := by
      simp only [partition, Result.charge]
      have := scan_cap (prepare a h 0) (h+1) (prepare a h) 2 h
      omega
    rw [work, Nat.succ_mul]
    split
    · omega
    · simp only
      split
      · omega
      · split
        · have h1 := ih (partition a h).keys (min h ((partition a h).cut-1)) k
          have h2 := Nat.mul_le_mul_left d
            (show 2*min h ((partition a h).cut-1)+4 ≤ 2*h+4 by omega)
          omega
        · let z := partition a h
          have h1 := ih (fun i => z.keys (i+z.cut+1)) (h-z.cut-1) (k-z.cut-1)
          have h2 := Nat.mul_le_mul_left d (show 2*(h-z.cut-1)+4 ≤ 2*h+4 by omega)
          dsimp [z] at *
          omega

end Introselect
