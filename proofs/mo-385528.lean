import OMAStatements.S_mo_385528
import Mathlib

namespace OMA.P385528

open OMA.S_mo_385528

/-- The indicator of zero in F_9 = F_3(sqrt 2). -/
noncomputable def d0 : ZMod 3 × ZMod 3 → ℂ := fun w => if w = 0 then 1 else 0

lemma ringChar_three : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

lemma two_not_square : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma std_ne_one : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) ≠ 1 := by
  intro h
  have h1 : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 0 := by
    rw [h, AddChar.one_apply, AddChar.map_zero_eq_one]
  exact absurd (ZMod.injective_stdAddChar h1) (by decide)

lemma fourier_d0 (z : ZMod 3 × ZMod 3) :
    S_mo_385528.fourier (2 : ZMod 3) ZMod.stdAddChar d0 z = 1 / 3 := by
  unfold S_mo_385528.fourier d0
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : tr (mul (2 : ZMod 3) z 0) = 0 := by
    simp [tr, mul]
  rw [this, neg_zero, AddChar.map_zero_eq_one, ZMod.card]
  norm_num

lemma lhs_eq : lpNorm 3 (S_mo_385528.fourier (2 : ZMod 3) ZMod.stdAddChar d0) = (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  unfold lpNorm
  simp only [fourier_d0]
  have hn : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hn, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
  have h3 : ((1 / 3 : ℝ) ^ (3 : ℝ)) = 1 / 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h3]
  norm_num

lemma rhs_norm : lpNorm (3 / 2) d0 = 1 := by
  unfold lpNorm d0
  have : ∀ w : ZMod 3 × ZMod 3,
      ‖(if w = 0 then (1 : ℂ) else 0)‖ ^ (3 / 2 : ℝ) = if w = 0 then 1 else 0 := by
    intro w
    split_ifs
    · simp
    · rw [norm_zero, Real.zero_rpow (by norm_num)]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.one_rpow]

theorem key : (3 : ℝ) ^ (2 / (3 : ℝ) - 2 / (3 / 2)) * 1 < (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [mul_one, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  norm_num

end OMA.P385528

open OMA.S_mo_385528 OMA.P385528 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385528.main) := by
  intro h
  have := h (ZMod 3) ringChar_three 2 two_not_square ZMod.stdAddChar std_ne_one (3 / 2) 3
    (by norm_num) (by norm_num) (by norm_num) d0
  rw [lhs_eq, rhs_norm, ZMod.card] at this
  push_cast at this
  exact absurd this (not_le.mpr key)
