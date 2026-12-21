module

public import Introselect

public section

open Introselect

namespace IntroselectChallenge

theorem descending_median (n : Nat) (size : 16 ≤ n) :
    medianPrefix n (reverseRanks n) =
      n + 2 + (if n % 2 = 0 then n / 2 + 2 else 0) :=
  Introselect.descending_median n size

theorem descending_quantile (n k : Nat) (size : 4 * n.log2 + 10 ≤ n)
    (lo : budget n + 1 ≤ k) (hi : k + budget n + 1 ≤ n) :
    quantilePrefix n k (reverseRanks n) = n - 1 + budget n * (n + 2 - budget n) :=
  Introselect.descending_quantile n k size lo hi

theorem median_vs_quantile (n : Nat) (size : 4096 ≤ n) :
    medianPrefix n (reverseRanks n) ≤ 2 * n ∧
    n * n.log2 ≤ quantilePrefix n ((n - 1) / 2) (reverseRanks n) :=
  Introselect.median_vs_quantile n size

theorem rotation_run {r h k d D : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (hd : d ≤ D) (fit : h / 2 + d * (r + 1) < h) :
    prefixCost r d h ≤ work D (rotated h r) h k ∧
      (d = D → work D (rotated h r) h k = prefixCost r d h) :=
  Introselect.rotation_run hr hb hk hd fit

theorem rotation_prefix {r h k d : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + d * (r + 1) < h) :
    2 * work d (rotated h r) h k + d * (d - 1) * (r + 1) = 2 * d * (h + 3) :=
  Introselect.rotation_prefix hr hb hk fit

theorem exact_rotation {r h k : Nat} (hr : 1 ≤ r) (hb : 2 * r ≤ h / 2)
    (hk : k ≤ h / 2) (fit : h / 2 + budget (h + 1) * (r + 1) < h) :
    let D := budget (h + 1)
    2 * work D (rotated h r) h k + D * (D - 1) * (r + 1) = 2 * D * (h + 3) :=
  Introselect.exact_rotation hr hb hk fit

theorem descending_exact {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    work (d + 3) a h k = (h + 3) + (p + v + 1) + (p + v - 1) + prefixCost 2 d (v - 3) :=
  Introselect.descending_exact P A

theorem descending_rotation {h r k d : Nat}
    (P : Plan (r - r / 2) (r / 2) h k d) :
    work (d + 3) (decreasing h r) h k =
      h + 3 + (r + 1) + (r - 1) + prefixCost 2 d (r / 2 - 3) :=
  Introselect.descending_rotation P

theorem descending_formula {a : Keys} {p v h k d : Nat}
    (P : Plan p v h k d) (A : Runway (p + v) h a) :
    2 * work (d + 3) a h k + 3 * (d * (d - 1)) =
      2 * (h + 3 + 2 * (p + v)) + 2 * d * v :=
  Introselect.descending_formula P A

theorem plan_of_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    Plan (r - r / 2) (r / 2) h (h / 2) d :=
  Introselect.plan_of_good big G

theorem median_cost_good {h d r : Nat} (big : 64 * (d + 3) ≤ h) (G : good h d r) :
    (d + 3) * (h / 5) ≤ medianCost h (d + 3) r :=
  Introselect.median_cost_good big G

theorem good_count (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    h / 2 - 6 * d - 55 ≤ total (fun r => if good h d r then 1 else 0) (h + 1) :=
  Introselect.good_count h d big

theorem phase_lower (h d : Nat) (big : 64 * (d + 3) ≤ h) :
    (h / 2 - 6 * d - 55) * ((d + 3) * (h / 5)) ≤ total (medianCost h (d + 3)) (h + 1) :=
  Introselect.phase_lower h d big

theorem work_cap (d : Nat) (a : Keys) (h k : Nat) :
    work d a h k ≤ d * (2 * h + 4) :=
  Introselect.work_cap d a h k

theorem phase_upper (h D : Nat) :
    total (medianCost h D) (h + 1) ≤ (h + 1) * (D * (2 * h + 4)) :=
  Introselect.phase_upper h D

theorem uniform_descending (n : Nat) (hn : 4096 ≤ n) :
    (n / 3) * (budget n * (n / 6)) ≤ total (medianCost (n - 1) (budget n)) n ∧
    total (medianCost (n - 1) (budget n)) n ≤ n * (budget n * (2 * n + 2)) :=
  Introselect.uniform_descending n hn

theorem long_budget (n : Nat) (hn : 4096 ≤ n) :
    (n / 3) * (((n - 1) / 64) * (n / 6)) ≤ total (medianCost (n - 1) ((n - 1) / 64)) n :=
  Introselect.long_budget n hn

theorem run_upper {U n c : Nat} {st : Stage} (x : Run U st n c) :
    c ≤ coefficient st * (U * n) :=
  Introselect.run_upper x

theorem full_average (n U : Nat) (hn : 4096 ≤ n) (cost : Nat → Nat)
    (contains : ∀ r, r < n → medianCost (n - 1) (budget n) r ≤ cost r)
    (model : ∀ r, r < n → Run U .fresh n (cost r)) :
    (n / 3) * (budget n * (n / 6)) ≤ total cost n ∧ total cost n ≤ n * (30 * (U * n)) :=
  Introselect.full_average n U hn cost contains model

end IntroselectChallenge
