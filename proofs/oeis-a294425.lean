import OMAStatements.S_oeis_a294425
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294425.main := by
  intro a b ha hb c o p _ q r
  have H : ∀ n, (a (n+2) : ℤ) = a (n+1) + a n + 2 * b (n+1) - b n - 1 := fun n => r (n+2) (by omega)
  have L : ∀ n, b n < b (n+1) := fun n => hb n.lt_succ_self
  have Z := fun n : ℕ => ha.monotone n.zero_le
  have B : ∀ n, b (n+1) ≤ 2*n+4 := by
    intro n
    induction n with
    | zero => exact q.le
    | succ n _ =>
      by_contra
      have N := fun i => (Nat.lt_or_ge i (n+1+1)).imp (fun h => hb.monotone (by omega : i ≤ n+1)) (hb.monotone (b := i))
      obtain ⟨k, _⟩ := (c (b (n+1)+1) (by omega)).2 fun ⟨i, _⟩ => by have := N i; omega
      obtain ⟨l, _⟩ := (c (b (n+1)+2) (by omega)).2 fun ⟨i, _⟩ => by have := N i; omega
      rcases k with _|j
      · have := L n; omega
      · have := H j; have := L j; have := Z j
        have : a (j+2) ≤ a l := ha.monotone (ha.lt_iff_lt.1 (by omega : a (j+1) < a l)); omega
  have A : ∀ n, (n+1)*(n+1) ≤ 7 * a n :=
    Nat.twoStepInduction (by omega) (by omega) fun n _ _ => by nlinarith [H n, L n, ha.id_le n, Z n]
  have t := Real.mul_self_sqrt (show (0:ℝ) ≤ 5 by simp)
  have := Real.sqrt_nonneg 5
  generalize Real.sqrt 5 = s at *
  have : 1 ≤ s := by nlinarith
  have : s ≤ 7/3 := by nlinarith
  have X : ∀ n, |(a (n+1) : ℝ) - (1+s)/2 * a n| ≤ 12*(n+1) := by
    intro n
    induction n with
    | zero => norm_num [o, p, abs_le]; constructor <;> nlinarith
    | succ n i =>
      have e : (a (n+2) : ℝ) = a (n+1) + a n + 2*b (n+1) - b n - 1 := by exact_mod_cast H n
      have : (b (n+1) : ℝ) ≤ 2*n+4 := by exact_mod_cast B n
      have : (b n : ℝ)+1 ≤ b (n+1) := by exact_mod_cast L n
      rw [abs_le] at i ⊢
      rw [show (a (n+1+1) : ℝ) - (1+s)/2 * a (n+1) = (1-s)/2 * (a (n+1) - (1+s)/2 * a n) + (2*b (n+1) - b n - 1) by
        linear_combination e - (a n/4 : ℝ) * t]
      push_cast
      constructor <;> nlinarith [(b n).cast_nonneg (α := ℝ)]
  have T := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 84
  rw [mul_zero] at T
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) T
  have : ((n:ℝ)+1)*(n+1) ≤ 7 * a n := by exact_mod_cast A n
  have p : (0:ℝ) < a n := Nat.cast_pos.2 (by have := Z n; omega)
  rw [Real.norm_eq_abs, show (a (n+1) : ℝ)/a n - (1+s)/2 = (a (n+1) - (1+s)/2*a n)/a n by field_simp,
    abs_div, abs_of_pos p, mul_one_div, div_le_div_iff₀ p (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (X n) (by positivity : (0:ℝ) ≤ n+1)]
