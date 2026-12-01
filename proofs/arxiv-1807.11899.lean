import OMAStatements.S_arxiv_1807_11899
import Mathlib

-- Lemma 9 of arXiv:1807.11899. Coefficientwise: in characteristic 2 the square of a series has
-- coefficients f_{n/2} at even n and 0 at odd n (off-diagonal terms cancel in pairs), and the
-- period-doubling sequence satisfies d_{2m} = 0, d_{2m+1} = 1 + d_m.

namespace OMA.Proof_arxiv_1807_11899

open PowerSeries Finset

theorem coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  rw [pow_two, coeff_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal n) (fun p => p.1 = p.2)]
  have h2 : ∑ p ∈ (antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      coeff p.1 f * coeff p.2 f = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro a _
      rw [mul_comm (coeff a.2 f)]
      exact CharTwo.add_self_eq_zero _
    · intro a ha _ h
      simp only [mem_filter] at ha
      apply ha.2
      rw [Prod.ext_iff] at h
      exact h.1.symm
    · intro a ha
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
      exact ⟨by omega, fun h => ha.2 h.symm⟩
    · intro a _
      rfl
  rw [h2, add_zero]
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    have : (antidiagonal (m + m)).filter (fun p => p.1 = p.2) = {(m, m)} := by
      ext ⟨i, j⟩
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_singleton, Prod.mk.injEq]
      omega
    rw [this, sum_singleton]
    have : (m + m) / 2 = m := by omega
    rw [this]
    generalize coeff m f = x
    revert x
    decide
  · have : (antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨i, j⟩
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, notMem_empty, iff_false, not_and]
      intro h1 h2
      apply he
      exact ⟨i, by omega⟩
    rw [this, sum_empty]

theorem d_even (m : ℕ) : OMA.S_arxiv_1807_11899.d (2 * m) = 0 := by
  unfold OMA.S_arxiv_1807_11899.d
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  rfl

theorem d_odd (m : ℕ) :
    OMA.S_arxiv_1807_11899.d (2 * m + 1) = 1 + OMA.S_arxiv_1807_11899.d m := by
  unfold OMA.S_arxiv_1807_11899.d
  have h : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [h, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  push_cast
  rfl

theorem main_proof :
    (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * OMA.S_arxiv_1807_11899.D ^ 2
      + (1 + X ^ 2) * OMA.S_arxiv_1807_11899.D + X = 0 := by
  have e : (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * OMA.S_arxiv_1807_11899.D ^ 2
      + (1 + X ^ 2) * OMA.S_arxiv_1807_11899.D + X
      = X ^ 1 * OMA.S_arxiv_1807_11899.D ^ 2 + X ^ 3 * OMA.S_arxiv_1807_11899.D ^ 2
        + OMA.S_arxiv_1807_11899.D + X ^ 2 * OMA.S_arxiv_1807_11899.D + X := by ring
  rw [e]
  ext n
  simp only [map_add, coeff_X_pow_mul', coeff_sq, coeff_X, map_zero]
  unfold OMA.S_arxiv_1807_11899.D
  simp only [coeff_mk]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · have h0 : OMA.S_arxiv_1807_11899.d 0 = 0 := d_even 0
      simp [h0]
    · have h1 : ¬ Even (2 * (m + 1) - 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
      have h3 : (if 3 ≤ 2 * (m + 1) then
          (if Even (2 * (m + 1) - 3) then OMA.S_arxiv_1807_11899.d ((2 * (m + 1) - 3) / 2)
            else 0) else (0 : ZMod 2)) = 0 := by
        rcases m with _ | m
        · rfl
        · have : ¬ Even (2 * (m + 1 + 1) - 3) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
          simp only [if_neg this, ite_self]
      have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
      have h4 : ¬ (2 * (m + 1) = 1) := by omega
      simp only [h3, h2, d_even, if_neg h1, if_neg h4, ite_self, add_zero]
  · rcases m with _ | m
    · have h0 : OMA.S_arxiv_1807_11899.d 0 = 0 := d_even 0
      have h1 : OMA.S_arxiv_1807_11899.d 1 = 1 := by
        have := d_odd 0
        rw [h0] at this
        simpa using this
      simp [h0, h1]
      decide
    · have a1 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
      have a2 : 2 * (m + 1) + 1 - 3 = 2 * m := by omega
      have a3 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      have a4 : ¬ (2 * (m + 1) + 1 = 1) := by omega
      have a5 : 2 * (m + 1) / 2 = m + 1 := by omega
      have a6 : 2 * m / 2 = m := by omega
      have b1 : 1 ≤ 2 * (m + 1) + 1 := by omega
      have b2 : 3 ≤ 2 * (m + 1) + 1 := by omega
      have b3 : 2 ≤ 2 * (m + 1) + 1 := by omega
      have c := d_odd (m + 1)
      simp only [a1, a2, a3, a5, a6, c, d_odd, if_pos b1, if_pos b2, if_pos b3,
        if_pos (even_two_mul _), if_neg a4]
      generalize OMA.S_arxiv_1807_11899.d (m + 1) = x
      generalize OMA.S_arxiv_1807_11899.d m = y
      revert x y
      decide

end OMA.Proof_arxiv_1807_11899

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11899.main :=
  OMA.Proof_arxiv_1807_11899.main_proof
