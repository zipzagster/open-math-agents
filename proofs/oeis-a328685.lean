import OMAStatements.S_oeis_a328685
import Mathlib

open OMA.S_oeis_a328685

theorem a328_sumIco (p q : ℕ) (h : p ≤ q) (α β : ℤ) :
    2 * ∑ k ∈ Finset.Ico p q, (α + β * k) =
      2 * ((q : ℤ) - p) * α + β * ((q : ℤ) * (q - 1) - p * (p - 1)) := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top hq, mul_add, ih]
    push_cast; ring

def a328_T' (n a b c k : ℕ) : ℤ :=
  if k ≤ a then 2 * (2*(n : ℤ) + k)
  else if k ≤ a + b then 2 * (2*(n : ℤ) + a)
  else if k ≤ a + b + c then
    2 * (2*((n : ℤ) + a) + b - k)
  else 2 * (2*((n : ℤ) + b - k) + 3*a + c)

theorem a328_T_eq (n k : ℕ) : T n k = a328_T' n (h1 n) (h2 n) (h3 n) k := by
  unfold T a328_T'; rfl

theorem a328_sum (n a b c N : ℕ) (h : a + b + c ≤ N) :
    2 * ∑ k ∈ Finset.range (N + 1), a328_T' n a b c k =
      (2 * ((a + 1 : ℕ) : ℤ) * (4 * n) + 2 * (((a + 1 : ℕ) : ℤ) * a)) +
      (2 * (b : ℤ) * (2 * (2 * n + a))) +
      (2 * (c : ℤ) * (2 * (2 * ((n : ℤ) + a) + b)) +
        (-2) * (((a + b + c + 1 : ℕ) : ℤ) * (a + b + c) - ((a + b + 1 : ℕ) : ℤ) * (a + b))) +
      (2 * (((N + 1 : ℕ) : ℤ) - (a + b + c + 1 : ℕ)) * (2 * (2 * ((n : ℤ) + b) + 3 * a + c) - 0) +
        (-4) * (((N + 1 : ℕ) : ℤ) * N - ((a + b + c + 1 : ℕ) : ℤ) * (a + b + c))) := by
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ N + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : a + 1 ≤ a + b + 1) (by omega : a + b + 1 ≤ N + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : a + b + 1 ≤ a + b + c + 1)
      (by omega : a + b + c + 1 ≤ N + 1)]
  have e1 : ∑ k ∈ Finset.Ico 0 (a + 1), a328_T' n a b c k =
      ∑ k ∈ Finset.Ico 0 (a + 1), ((4 * (n : ℤ)) + 2 * k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [a328_T', if_pos (by omega)]; ring
  have e2 : ∑ k ∈ Finset.Ico (a + 1) (a + b + 1), a328_T' n a b c k =
      ∑ k ∈ Finset.Ico (a + 1) (a + b + 1), ((2 * (2 * (n : ℤ) + a)) + 0 * k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [a328_T', if_neg (by omega), if_pos (by omega)]; ring
  have e3 : ∑ k ∈ Finset.Ico (a + b + 1) (a + b + c + 1), a328_T' n a b c k =
      ∑ k ∈ Finset.Ico (a + b + 1) (a + b + c + 1), ((2 * (2 * ((n : ℤ) + a) + b)) + (-2) * k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [a328_T', if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
  have e4 : ∑ k ∈ Finset.Ico (a + b + c + 1) (N + 1), a328_T' n a b c k =
      ∑ k ∈ Finset.Ico (a + b + c + 1) (N + 1),
        ((2 * (2 * ((n : ℤ) + b) + 3 * a + c) - 0) + (-4) * k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [a328_T', if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  rw [e1, e2, e3, e4]
  have q1 := a328_sumIco 0 (a + 1) (by omega) (4 * (n : ℤ)) 2
  have q2 := a328_sumIco (a + 1) (a + b + 1) (by omega) (2 * (2 * (n : ℤ) + a)) 0
  have q3 := a328_sumIco (a + b + 1) (a + b + c + 1) (by omega) (2 * (2 * ((n : ℤ) + a) + b)) (-2)
  have q4 := a328_sumIco (a + b + c + 1) (N + 1) (by omega)
    (2 * (2 * ((n : ℤ) + b) + 3 * a + c) - 0) (-4)
  push_cast at q1 q2 q3 q4 ⊢
  linear_combination q1 + q2 + q3 + q4

theorem a328_cs (n : ℕ) (r : ℕ) (hr : n % 4 = r) :
    c n = (if r % 2 = 0 then 1 else -1) ∧
      s n = (if r = 1 then 1 else if r = 3 then -1 else 0) := by
  unfold c s
  have : n % 2 = r % 2 := by omega
  rw [this, hr]; exact ⟨rfl, rfl⟩

theorem a328_toNat (z : ℤ) (q : ℤ) (hz : z = 8 * q) (hq : 0 ≤ q) : ((z / 8).toNat : ℤ) = q := by
  rw [hz, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hq]

theorem a328_main (n : ℕ) (hn : 5 ≤ n) :
    a n = let m : ℤ := (n / 4 : ℕ)
      if n % 4 = 0 then 160*m^4 + 224*m^3 - 152*m^2 + 168*m - 96
      else if n % 4 = 1 then 160*m^4 + 384*m^3 + 96*m^2 + 104*m - 28
      else if n % 4 = 2 then 160*m^4 + 544*m^3 + 424*m^2 + 264*m - 12
      else 160*m^4 + 704*m^3 + 928*m^2 + 552*m + 120 := by
  have hn2 : ¬ n ≤ 2 := by omega
  have hn4 : ¬ n ≤ 4 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn4' : n ≠ 4 := by omega
  set m := n / 4 with hm
  have hnm : n = 4 * m + n % 4 := by omega
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hc, hs⟩ := a328_cs n (n % 4) rfl
  -- values of h2, h3, h4 as integers
  have H4 : (h4 n : ℤ) = 4 * (m : ℤ) ^ 2 + (6 + 2 * (n % 4 : ℕ)) * m - (if n % 4 = 0 then 4
      else if n % 4 = 1 then 3 else if n % 4 = 2 then 0 else -5) := by
    unfold h4; rw [if_neg hn2]
    apply a328_toNat
    · rw [hc, hs]
      have hnz : (n : ℤ) = 4 * m + ((n % 4 : ℕ) : ℤ) := by exact_mod_cast hnm
      rw [hnz]
      interval_cases h : n % 4 <;> simp <;> ring
    · interval_cases h : n % 4 <;> simp <;> nlinarith
  have hnz : (n : ℤ) = 4 * m + ((n % 4 : ℕ) : ℤ) := by exact_mod_cast hnm
  have H2 : (h2 n : ℤ) = 4 * (m : ℤ) ^ 2 + (2 * (n % 4 : ℕ) - 10) * m + (if n % 4 = 0 then 12
      else if n % 4 = 1 then 4 else if n % 4 = 2 then 8 else 0) := by
    unfold h2; rw [if_neg hn4]
    apply a328_toNat
    · rw [hc, hs, hnz]
      interval_cases h : n % 4 <;> simp <;> ring
    · have hm1 : 1 ≤ m := by omega
      have hm2 : n % 4 = 0 → 2 ≤ m := by omega
      interval_cases h : n % 4 <;> simp <;> nlinarith
  have H3 : (h3 n : ℤ) = if n % 4 = 1 then 4 else 0 := by
    unfold h3
    rw [if_neg hn4', if_neg hn1, hc, hs]
    interval_cases h : n % 4 <;> simp
  have hsum : h2 n + h3 n + h4 n ≤ n ^ 2 := by
    have : ((h2 n + h3 n + h4 n : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [H2, H3, H4, hnz]
      have hm1 : 1 ≤ m := by omega
      interval_cases h : n % 4 <;> simp <;> nlinarith
    exact_mod_cast this
  have H1 : (h1 n : ℤ) = (n : ℤ) ^ 2 - (h2 n + h3 n + h4 n) := by
    unfold h1; push_cast [Nat.cast_sub hsum]; ring
  have habc : h1 n + h2 n + h3 n ≤ n ^ 2 := by unfold h1; omega
  have key := a328_sum n (h1 n) (h2 n) (h3 n) (n ^ 2) habc
  have ha : a n = ∑ k ∈ Finset.range (n ^ 2 + 1), a328_T' n (h1 n) (h2 n) (h3 n) k := by
    unfold a; exact Finset.sum_congr rfl (fun k _ => a328_T_eq n k)
  rw [← ha] at key
  push_cast at key
  rw [H1, H2, H3, H4] at key
  rw [hnz] at key
  show a n = _
  have hm1 : 1 ≤ m := by omega
  interval_cases h : n % 4 <;> simp at key ⊢ <;>
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ) ≠ 0) <;> linear_combination key

def a328_P (r : ℕ) (m : ℤ) : ℤ :=
  if r = 0 then 160*m^4 + 224*m^3 - 152*m^2 + 168*m - 96
  else if r = 1 then 160*m^4 + 384*m^3 + 96*m^2 + 104*m - 28
  else if r = 2 then 160*m^4 + 544*m^3 + 424*m^2 + 264*m - 12
  else 160*m^4 + 704*m^3 + 928*m^2 + 552*m + 120

theorem a328_aval (m r : ℕ) (hr : r < 4) (h5 : 5 ≤ 4 * m + r) :
    a (4 * m + r) = a328_P r (m : ℤ) := by
  rw [a328_main _ h5]
  have e1 : (4 * m + r) / 4 = m := by omega
  have e2 : (4 * m + r) % 4 = r := by omega
  simp only [e1, e2, a328_P]

theorem a328_rec : ∀ n : ℕ, 18 < n → a n =
      2*a (n-1)-a (n-2)+3*a (n-4)-6*a (n-5)+3*a (n-6)-
      3*a (n-8)+6*a (n-9)-3*a (n-10)+a (n-12)-2*a (n-13)+a (n-14) := by
  intro n hn
  obtain ⟨M, r, hr, rfl⟩ : ∃ M r, r < 4 ∧ n = 4 * (M + 4) + r := ⟨n / 4 - 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · -- r = 0
    rw [(show 4 * (M + 4) + 0 - 1 = 4 * (M + 3) + 3 by omega),
      (show 4 * (M + 4) + 0 - 2 = 4 * (M + 3) + 2 by omega),
      (show 4 * (M + 4) + 0 - 4 = 4 * (M + 3) + 0 by omega),
      (show 4 * (M + 4) + 0 - 5 = 4 * (M + 2) + 3 by omega),
      (show 4 * (M + 4) + 0 - 6 = 4 * (M + 2) + 2 by omega),
      (show 4 * (M + 4) + 0 - 8 = 4 * (M + 2) + 0 by omega),
      (show 4 * (M + 4) + 0 - 9 = 4 * (M + 1) + 3 by omega),
      (show 4 * (M + 4) + 0 - 10 = 4 * (M + 1) + 2 by omega),
      (show 4 * (M + 4) + 0 - 12 = 4 * (M + 1) + 0 by omega),
      (show 4 * (M + 4) + 0 - 13 = 4 * (M + 0) + 3 by omega),
      (show 4 * (M + 4) + 0 - 14 = 4 * (M + 0) + 2 by omega)]
    rw [a328_aval (M + 4) 0 (by norm_num) (by omega),
      a328_aval (M + 3) 3 (by norm_num) (by omega),
      a328_aval (M + 3) 2 (by norm_num) (by omega),
      a328_aval (M + 3) 0 (by norm_num) (by omega),
      a328_aval (M + 2) 3 (by norm_num) (by omega),
      a328_aval (M + 2) 2 (by norm_num) (by omega),
      a328_aval (M + 2) 0 (by norm_num) (by omega),
      a328_aval (M + 1) 3 (by norm_num) (by omega),
      a328_aval (M + 1) 2 (by norm_num) (by omega),
      a328_aval (M + 1) 0 (by norm_num) (by omega),
      a328_aval (M + 0) 3 (by norm_num) (by omega),
      a328_aval (M + 0) 2 (by norm_num) (by omega)]
    simp only [a328_P]; push_cast; ring
  · -- r = 1
    rw [(show 4 * (M + 4) + 1 - 1 = 4 * (M + 4) + 0 by omega),
      (show 4 * (M + 4) + 1 - 2 = 4 * (M + 3) + 3 by omega),
      (show 4 * (M + 4) + 1 - 4 = 4 * (M + 3) + 1 by omega),
      (show 4 * (M + 4) + 1 - 5 = 4 * (M + 3) + 0 by omega),
      (show 4 * (M + 4) + 1 - 6 = 4 * (M + 2) + 3 by omega),
      (show 4 * (M + 4) + 1 - 8 = 4 * (M + 2) + 1 by omega),
      (show 4 * (M + 4) + 1 - 9 = 4 * (M + 2) + 0 by omega),
      (show 4 * (M + 4) + 1 - 10 = 4 * (M + 1) + 3 by omega),
      (show 4 * (M + 4) + 1 - 12 = 4 * (M + 1) + 1 by omega),
      (show 4 * (M + 4) + 1 - 13 = 4 * (M + 1) + 0 by omega),
      (show 4 * (M + 4) + 1 - 14 = 4 * (M + 0) + 3 by omega)]
    rw [a328_aval (M + 4) 1 (by norm_num) (by omega),
      a328_aval (M + 4) 0 (by norm_num) (by omega),
      a328_aval (M + 3) 3 (by norm_num) (by omega),
      a328_aval (M + 3) 1 (by norm_num) (by omega),
      a328_aval (M + 3) 0 (by norm_num) (by omega),
      a328_aval (M + 2) 3 (by norm_num) (by omega),
      a328_aval (M + 2) 1 (by norm_num) (by omega),
      a328_aval (M + 2) 0 (by norm_num) (by omega),
      a328_aval (M + 1) 3 (by norm_num) (by omega),
      a328_aval (M + 1) 1 (by norm_num) (by omega),
      a328_aval (M + 1) 0 (by norm_num) (by omega),
      a328_aval (M + 0) 3 (by norm_num) (by omega)]
    simp only [a328_P]; push_cast; ring
  · -- r = 2
    rw [(show 4 * (M + 4) + 2 - 1 = 4 * (M + 4) + 1 by omega),
      (show 4 * (M + 4) + 2 - 2 = 4 * (M + 4) + 0 by omega),
      (show 4 * (M + 4) + 2 - 4 = 4 * (M + 3) + 2 by omega),
      (show 4 * (M + 4) + 2 - 5 = 4 * (M + 3) + 1 by omega),
      (show 4 * (M + 4) + 2 - 6 = 4 * (M + 3) + 0 by omega),
      (show 4 * (M + 4) + 2 - 8 = 4 * (M + 2) + 2 by omega),
      (show 4 * (M + 4) + 2 - 9 = 4 * (M + 2) + 1 by omega),
      (show 4 * (M + 4) + 2 - 10 = 4 * (M + 2) + 0 by omega),
      (show 4 * (M + 4) + 2 - 12 = 4 * (M + 1) + 2 by omega),
      (show 4 * (M + 4) + 2 - 13 = 4 * (M + 1) + 1 by omega),
      (show 4 * (M + 4) + 2 - 14 = 4 * (M + 1) + 0 by omega)]
    rw [a328_aval (M + 4) 2 (by norm_num) (by omega),
      a328_aval (M + 4) 1 (by norm_num) (by omega),
      a328_aval (M + 4) 0 (by norm_num) (by omega),
      a328_aval (M + 3) 2 (by norm_num) (by omega),
      a328_aval (M + 3) 1 (by norm_num) (by omega),
      a328_aval (M + 3) 0 (by norm_num) (by omega),
      a328_aval (M + 2) 2 (by norm_num) (by omega),
      a328_aval (M + 2) 1 (by norm_num) (by omega),
      a328_aval (M + 2) 0 (by norm_num) (by omega),
      a328_aval (M + 1) 2 (by norm_num) (by omega),
      a328_aval (M + 1) 1 (by norm_num) (by omega),
      a328_aval (M + 1) 0 (by norm_num) (by omega)]
    simp only [a328_P]; push_cast; ring
  · -- r = 3
    rw [(show 4 * (M + 4) + 3 - 1 = 4 * (M + 4) + 2 by omega),
      (show 4 * (M + 4) + 3 - 2 = 4 * (M + 4) + 1 by omega),
      (show 4 * (M + 4) + 3 - 4 = 4 * (M + 3) + 3 by omega),
      (show 4 * (M + 4) + 3 - 5 = 4 * (M + 3) + 2 by omega),
      (show 4 * (M + 4) + 3 - 6 = 4 * (M + 3) + 1 by omega),
      (show 4 * (M + 4) + 3 - 8 = 4 * (M + 2) + 3 by omega),
      (show 4 * (M + 4) + 3 - 9 = 4 * (M + 2) + 2 by omega),
      (show 4 * (M + 4) + 3 - 10 = 4 * (M + 2) + 1 by omega),
      (show 4 * (M + 4) + 3 - 12 = 4 * (M + 1) + 3 by omega),
      (show 4 * (M + 4) + 3 - 13 = 4 * (M + 1) + 2 by omega),
      (show 4 * (M + 4) + 3 - 14 = 4 * (M + 1) + 1 by omega)]
    rw [a328_aval (M + 4) 3 (by norm_num) (by omega),
      a328_aval (M + 4) 2 (by norm_num) (by omega),
      a328_aval (M + 4) 1 (by norm_num) (by omega),
      a328_aval (M + 3) 3 (by norm_num) (by omega),
      a328_aval (M + 3) 2 (by norm_num) (by omega),
      a328_aval (M + 3) 1 (by norm_num) (by omega),
      a328_aval (M + 2) 3 (by norm_num) (by omega),
      a328_aval (M + 2) 2 (by norm_num) (by omega),
      a328_aval (M + 2) 1 (by norm_num) (by omega),
      a328_aval (M + 1) 3 (by norm_num) (by omega),
      a328_aval (M + 1) 2 (by norm_num) (by omega),
      a328_aval (M + 1) 1 (by norm_num) (by omega)]
    simp only [a328_P]; push_cast; ring

theorem a328_bound (n : ℕ) (hn : 5 ≤ n) : |(a n : ℝ) - 5 * (n : ℝ) ^ 4 / 8| ≤ 20 * (n : ℝ) ^ 3 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hm : 1 ≤ m := by omega
  rw [a328_aval m r hr hn]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_le]
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals
    simp only [a328_P]
    push_cast
    constructor <;> nlinarith [pow_pos (by linarith : (0:ℝ) < m) 2, pow_pos (by linarith : (0:ℝ) < m) 3,
      mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℝ) ≤ (m:ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℝ) ≤ (m:ℝ))]

theorem a328_asym : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 5*(n : ℝ)^4/8) := by
  have h1 : (fun n : ℕ => (a n : ℝ) - 5 * (n : ℝ) ^ 4 / 8) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 20 (Filter.eventually_atTop.2 ⟨5, fun n hn => ?_⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 3)]
    exact a328_bound n hn
  have h2 : (fun n : ℕ => (n : ℝ) ^ 3) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 4) :=
    (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 3 < 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have h3 : (fun n : ℕ => (n : ℝ) ^ 3) =o[Filter.atTop] (fun n : ℕ => 5 * (n : ℝ) ^ 4 / 8) := by
    have := h2.const_mul_right' (c := (5 / 8 : ℝ)) (by norm_num)
    refine this.congr_right (fun n => ?_)
    ring
  exact h1.trans_isLittleO h3

theorem a328_small : a 0 = 0 ∧ a 1 = 4 ∧ a 2 = 28 ∧ a 3 = 120 ∧ a 4 = 320 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def a328_q (j : ℕ) : ℤ := [1, -2, 1, 0, -3, 6, -3, 0, 3, -6, 3, 0, -1, 2, -1].getD j 0

def a328_r (j : ℕ) : ℤ :=
  [0, 4, 20, 68, 108, 184, 208, 216, 112, 116, -28, 20, -68, 16, -24, 48, -56, 32, -16].getD j 0

def a328_t (k : ℕ) : ℤ :=
  [0, 4, 28, 120, 320, 716, 1380, 2464, 3984, 6196, 9124, 13128, 18048, 24476, 32244, 42096,
    53440, 67460, 83604].getD k 0

theorem a328_tab (k : ℕ) (hk : k ≤ 18) : a k = a328_t k := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := a328_small
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ k = 4 * m + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases h5 : 5 ≤ 4 * m + r
  · rw [a328_aval m r hr h5]
    have hm : m ≤ 4 := by omega
    interval_cases m <;> interval_cases r <;> first | omega | (simp [a328_P, a328_t])
  · have hm : m ≤ 1 := by omega
    interval_cases m <;> interval_cases r <;> first | omega | (simp_all [a328_t])

theorem a328_check : ∀ n < 19, (∑ x ∈ Finset.range 15, a328_q x * if x ≤ n then a328_t (n - x) else 0) =
    ∑ x ∈ Finset.range 19, a328_r x * if n = x then 1 else 0 := by
  decide +kernel

open PowerSeries in
theorem a328_gf : (1-X)^5 * (1+X)^3 * (1+X^2)^3 * G =
      4*X*(1+5*X+17*X^2+27*X^3+46*X^4+52*X^5+54*X^6+
        28*X^7+29*X^8-7*X^9+5*X^10-17*X^11+4*X^12-
        6*X^13+12*X^14-14*X^15+8*X^16-4*X^17) := by
  have hD : ((1-X)^5 * (1+X)^3 * (1+X^2)^3 : PowerSeries ℤ) =
      ∑ j ∈ Finset.range 15, C (a328_q j) * X ^ j := by
    simp [Finset.sum_range_succ, a328_q]
    ring
  have hR : (4*X*(1+5*X+17*X^2+27*X^3+46*X^4+52*X^5+54*X^6+
        28*X^7+29*X^8-7*X^9+5*X^10-17*X^11+4*X^12-
        6*X^13+12*X^14-14*X^15+8*X^16-4*X^17) : PowerSeries ℤ) =
      ∑ j ∈ Finset.range 19, C (a328_r j) * X ^ j := by
    simp [Finset.sum_range_succ, a328_r]
    ring
  rw [hD, hR]
  ext n
  rw [Finset.sum_mul, map_sum, map_sum]
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, G, coeff_mk]
  rcases Nat.lt_or_ge n 19 with hn | hn
  · rw [← a328_check n hn]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    split_ifs with h
    · rw [a328_tab (n - x) (by omega)]
    · rfl
  · have h0 : ∑ j ∈ Finset.range 19, a328_r j * (if n = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), mul_zero]
    rw [h0]
    have hrec := a328_rec n (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a328_q]
    simp only [List.getD_cons_succ, List.getD_cons_zero, if_pos (show (0:ℕ) ≤ n by omega)]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [Nat.sub_zero]
    linear_combination hrec

theorem OMA.solution : type_of% @OMA.S_oeis_a328685.main :=
  ⟨a328_gf, a328_rec, a328_asym⟩
