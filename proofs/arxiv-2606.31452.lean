import OMAStatements.S_arxiv_2606_31452

-- Proof of Proposition 5.8 of arXiv:2606.31452 (first strong Ziegler pair over C).

namespace OMA.Solution_arxiv_2606_31452

open scoped BigOperators
open MvPolynomial
open OMA.S_arxiv_2606_31452

-- Section 1: Partial derivatives and evaluations of the four defining quadratics

private lemma pderiv_two (k : Coordinates) : pderiv k (2 : PlanePolynomial) = 0 := by
  rw [show (2 : PlanePolynomial) = C 2 from (map_ofNat C 2).symm]
  exact pderiv_C

private lemma pderiv_three (k : Coordinates) : pderiv k (3 : PlanePolynomial) = 0 := by
  rw [show (3 : PlanePolynomial) = C 3 from (map_ofNat C 3).symm]
  exact pderiv_C

private lemma pderiv_A1_0 (k : Coordinates) :
    pderiv k (arrangementOne 0) =
      match k with
      | ⟨0, _⟩ => 2 * X 0
      | ⟨1, _⟩ => 4 * X 1
      | ⟨2, _⟩ => -6 * X 2 := by
  fin_cases k <;> (simp [arrangementOne, pderiv_two, pderiv_three]; try ring)

private lemma pderiv_A1_1 (k : Coordinates) :
    pderiv k (arrangementOne 1) =
      match k with
      | ⟨0, _⟩ => 2 * X 0
      | ⟨1, _⟩ => 2 * X 1
      | ⟨2, _⟩ => -4 * X 2 := by
  fin_cases k <;> (simp [arrangementOne, pderiv_two]; try ring)

private lemma pderiv_A1_2 (k : Coordinates) :
    pderiv k (arrangementOne 2) =
      match k with
      | ⟨0, _⟩ => 2 * X 0
      | ⟨1, _⟩ => X 2
      | ⟨2, _⟩ => X 1 - 4 * X 2 := by
  fin_cases k <;> (simp [arrangementOne, pderiv_two]; try ring)

private lemma pderiv_A2_0 (k : Coordinates) :
    pderiv k (arrangementTwo 0) = pderiv k (arrangementOne 0) := by
  simp [arrangementOne, arrangementTwo]

private lemma pderiv_A2_1 (k : Coordinates) :
    pderiv k (arrangementTwo 1) = pderiv k (arrangementOne 1) := by
  simp [arrangementOne, arrangementTwo]

private lemma pderiv_A2_2 (k : Coordinates) :
    pderiv k (arrangementTwo 2) =
      match k with
      | ⟨0, _⟩ => 2 * X 0 + 2 * X 2
      | ⟨1, _⟩ => 2 * X 2
      | ⟨2, _⟩ => 2 * X 0 + 2 * X 1 - 2 * X 2 := by
  fin_cases k <;> (simp [arrangementTwo, pderiv_two]; try ring)

private lemma affEval_A1_0 (p : AffinePoint) :
    affEval (arrangementOne 0) p = p 0 ^ 2 + 2 * p 1 ^ 2 - 3 := by
  simp [affEval, arrangementOne]

private lemma affEval_A1_1 (p : AffinePoint) :
    affEval (arrangementOne 1) p = p 0 ^ 2 + p 1 ^ 2 - 2 := by
  simp [affEval, arrangementOne]

private lemma affEval_A1_2 (p : AffinePoint) :
    affEval (arrangementOne 2) p = p 0 ^ 2 + p 1 - 2 := by
  simp [affEval, arrangementOne]

private lemma affEval_A2_0 (p : AffinePoint) :
    affEval (arrangementTwo 0) p = p 0 ^ 2 + 2 * p 1 ^ 2 - 3 := by
  simp [affEval, arrangementTwo]

private lemma affEval_A2_1 (p : AffinePoint) :
    affEval (arrangementTwo 1) p = p 0 ^ 2 + p 1 ^ 2 - 2 := by
  simp [affEval, arrangementTwo]

private lemma affEval_A2_2 (p : AffinePoint) :
    affEval (arrangementTwo 2) p = p 0 ^ 2 + 2 * p 0 + 2 * p 1 - 1 := by
  simp [affEval, arrangementTwo]

-- Section 2: SmoothAndTransverse for both arrangements

private lemma jac_antisymm {a b c d : ℂ} (h : a * d - b * c ≠ 0) : c * b - d * a ≠ 0 := by
  intro h0
  apply h
  linear_combination -h0

private lemma smooth_and_transverse_one : SmoothAndTransverse arrangementOne := by
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv _
    by_contra h
    push Not at h
    apply hv
    funext k
    fin_cases i
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A1_0] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A1_1] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A1_2] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · exact h0
      · change v 1 = 0; linear_combination h2 + 4 * h1
      · exact h1
  · intro x y i j hxy hij ⟨hi, hj⟩
    have hkill : ∀ (a b : ℂ), a = 0 → b = 0 → (a ≠ 0 ∨ b ≠ 0) → False := by
      intro a b ha hb hab
      rcases hab with h | h <;> exact h (by assumption)
    fin_cases i <;> fin_cases j <;> simp [arrangementOne] at hij hi hj
    · exact hkill x y (sq_eq_zero_iff.mp (by linear_combination 2 * hj - hi))
        (sq_eq_zero_iff.mp (by linear_combination hi - hj)) hxy
    · exact hkill x y hj (sq_eq_zero_iff.mp (by rw [hj] at hi; linear_combination hi / 2)) hxy
    · exact hkill x y (sq_eq_zero_iff.mp (by linear_combination 2 * hi - hj))
        (sq_eq_zero_iff.mp (by linear_combination hj - hi)) hxy
    · exact hkill x y hj (sq_eq_zero_iff.mp (by rw [hj] at hi; linear_combination hi)) hxy
    · exact hkill x y hi (sq_eq_zero_iff.mp (by rw [hi] at hj; linear_combination hj / 2)) hxy
    · exact hkill x y hi (sq_eq_zero_iff.mp (by rw [hi] at hj; linear_combination hj)) hxy
  · intro p i j hij hi hj
    have h01 : Incident arrangementOne p 0 → Incident arrangementOne p 1 →
        affEval (pderiv 0 (arrangementOne 0)) p * affEval (pderiv 1 (arrangementOne 1)) p -
          affEval (pderiv 1 (arrangementOne 0)) p * affEval (pderiv 0 (arrangementOne 1)) p ≠ 0 := by
      intro h0 h1 hd
      rw [Incident, affEval_A1_0] at h0
      rw [Incident, affEval_A1_1] at h1
      simp only [pderiv_A1_0, pderiv_A1_1, affEval] at hd
      simp at hd
      have h16 : (16 : ℂ) = 0 := by
        linear_combination -(4 * p 0 * p 1) * hd - 16 * p 1 ^ 2 * (2 * h1 - h0) - 16 * (h0 - h1)
      norm_num at h16
    have h02 : Incident arrangementOne p 0 → Incident arrangementOne p 2 →
        affEval (pderiv 0 (arrangementOne 0)) p * affEval (pderiv 1 (arrangementOne 2)) p -
          affEval (pderiv 1 (arrangementOne 0)) p * affEval (pderiv 0 (arrangementOne 2)) p ≠ 0 := by
      intro h0 h2 hd
      rw [Incident, affEval_A1_0] at h0
      rw [Incident, affEval_A1_2] at h2
      simp only [pderiv_A1_0, pderiv_A1_2, affEval] at hd
      simp at hd
      have hfac : (2 * p 1 + 1) * (p 1 - 1) = 0 := by linear_combination h0 - h2
      rcases mul_eq_zero.mp hfac with hy | hy
      · have hx : p 0 = 0 := by linear_combination (hd + 4 * p 0 * hy) / 6
        have h5 : (5 : ℂ) = 0 := by linear_combination hy - 2 * h2 + 2 * p 0 * hx
        norm_num at h5
      · have hx : p 0 = 0 := by linear_combination -(hd + 8 * p 0 * hy) / 6
        have h1 : (1 : ℂ) = 0 := by linear_combination hy - h2 + p 0 * hx
        norm_num at h1
    have h12 : Incident arrangementOne p 1 → Incident arrangementOne p 2 →
        affEval (pderiv 0 (arrangementOne 1)) p * affEval (pderiv 1 (arrangementOne 2)) p -
          affEval (pderiv 1 (arrangementOne 1)) p * affEval (pderiv 0 (arrangementOne 2)) p ≠ 0 := by
      intro h1 h2 hd
      rw [Incident, affEval_A1_1] at h1
      rw [Incident, affEval_A1_2] at h2
      simp only [pderiv_A1_1, pderiv_A1_2, affEval] at hd
      simp at hd
      have hfac : p 1 * (p 1 - 1) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp hfac with hy | hy
      · have hx : p 0 = 0 := by linear_combination (hd + 4 * p 0 * hy) / 2
        have h2' : (2 : ℂ) = 0 := by linear_combination hy - h2 + p 0 * hx
        norm_num at h2'
      · have hx : p 0 = 0 := by linear_combination -(hd + 4 * p 0 * hy) / 2
        have h1' : (1 : ℂ) = 0 := by linear_combination hy - h2 + p 0 * hx
        norm_num at h1'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01 hi hj
    · exact h02 hi hj
    · exact jac_antisymm (h01 hj hi)
    · exact absurd rfl hij
    · exact h12 hi hj
    · exact jac_antisymm (h02 hj hi)
    · exact jac_antisymm (h12 hj hi)
    · exact absurd rfl hij

private lemma smooth_and_transverse_two : SmoothAndTransverse arrangementTwo := by
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv _
    by_contra h
    push Not at h
    apply hv
    funext k
    fin_cases i
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A2_0, pderiv_A1_0] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A2_1, pderiv_A1_1] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      dsimp at h0 h1 h2
      rw [pderiv_A2_2] at h0 h1 h2
      simp at h0 h1 h2
      fin_cases k
      · change v 0 = 0; linear_combination (h0 - 2 * h1) / 2
      · change v 1 = 0; linear_combination (h2 - h0 + 4 * h1) / 2
      · exact h1
  · intro x y i j hxy hij ⟨hi, hj⟩
    have hkill : ∀ (a b : ℂ), a = 0 → b = 0 → (a ≠ 0 ∨ b ≠ 0) → False := by
      intro a b ha hb hab
      rcases hab with h | h <;> exact h (by assumption)
    fin_cases i <;> fin_cases j <;> simp [arrangementTwo] at hij hi hj
    · exact hkill x y (sq_eq_zero_iff.mp (by linear_combination 2 * hj - hi))
        (sq_eq_zero_iff.mp (by linear_combination hi - hj)) hxy
    · exact hkill x y hj (sq_eq_zero_iff.mp (by rw [hj] at hi; linear_combination hi / 2)) hxy
    · exact hkill x y (sq_eq_zero_iff.mp (by linear_combination 2 * hi - hj))
        (sq_eq_zero_iff.mp (by linear_combination hj - hi)) hxy
    · exact hkill x y hj (sq_eq_zero_iff.mp (by rw [hj] at hi; linear_combination hi)) hxy
    · exact hkill x y hi (sq_eq_zero_iff.mp (by rw [hi] at hj; linear_combination hj / 2)) hxy
    · exact hkill x y hi (sq_eq_zero_iff.mp (by rw [hi] at hj; linear_combination hj)) hxy
  · intro p i j hij hi hj
    have h01 : Incident arrangementTwo p 0 → Incident arrangementTwo p 1 →
        affEval (pderiv 0 (arrangementTwo 0)) p * affEval (pderiv 1 (arrangementTwo 1)) p -
          affEval (pderiv 1 (arrangementTwo 0)) p * affEval (pderiv 0 (arrangementTwo 1)) p ≠ 0 := by
      intro h0 h1 hd
      rw [Incident, affEval_A2_0] at h0
      rw [Incident, affEval_A2_1] at h1
      simp only [pderiv_A2_0, pderiv_A2_1, pderiv_A1_0, pderiv_A1_1, affEval] at hd
      simp at hd
      have h16 : (16 : ℂ) = 0 := by
        linear_combination -(4 * p 0 * p 1) * hd - 16 * p 1 ^ 2 * (2 * h1 - h0) - 16 * (h0 - h1)
      norm_num at h16
    have h02 : Incident arrangementTwo p 0 → Incident arrangementTwo p 2 →
        affEval (pderiv 0 (arrangementTwo 0)) p * affEval (pderiv 1 (arrangementTwo 2)) p -
          affEval (pderiv 1 (arrangementTwo 0)) p * affEval (pderiv 0 (arrangementTwo 2)) p ≠ 0 := by
      intro h0 h2 hd
      rw [Incident, affEval_A2_0] at h0
      rw [Incident, affEval_A2_2] at h2
      simp only [pderiv_A2_0, pderiv_A1_0, pderiv_A2_2, affEval] at hd
      simp at hd
      have hx : p 0 - (p 1 ^ 2 - p 1 - 1) = 0 := by linear_combination -(h0 - h2) / 2
      have hfac : (p 1 - 1) * (p 1 + 1) * (p 1 ^ 2 - 2 * p 1 + 2) = 0 := by
        linear_combination h0 - (p 0 + p 1 ^ 2 - p 1 - 1) * hx
      rcases mul_eq_zero.mp hfac with h12 | hq
      · rcases mul_eq_zero.mp h12 with hy | hy
        · have hx' : p 0 + 1 = 0 := by linear_combination hx + p 1 * hy
          have h4 : (4 : ℂ) = 0 := by linear_combination -hd + (4 - 8 * p 1) * hx'
          norm_num at h4
        · have hx' : p 0 - 1 = 0 := by linear_combination hx + (p 1 - 2) * hy
          have h20 : (20 : ℂ) = 0 := by linear_combination hd - (4 - 8 * p 1) * hx' + 16 * hy
          norm_num at h20
      · have hx' : p 0 - (p 1 - 3) = 0 := by linear_combination hx + hq
        have hy1 : p 1 + 1 = 0 := by linear_combination (hd - (4 - 8 * p 1) * hx' + 8 * hq) / 4
        have h5 : (5 : ℂ) = 0 := by linear_combination hq - (p 1 - 3) * hy1
        norm_num at h5
    have h12 : Incident arrangementTwo p 1 → Incident arrangementTwo p 2 →
        affEval (pderiv 0 (arrangementTwo 1)) p * affEval (pderiv 1 (arrangementTwo 2)) p -
          affEval (pderiv 1 (arrangementTwo 1)) p * affEval (pderiv 0 (arrangementTwo 2)) p ≠ 0 := by
      intro h1 h2 hd
      rw [Incident, affEval_A2_1] at h1
      rw [Incident, affEval_A2_2] at h2
      simp only [pderiv_A2_1, pderiv_A1_1, pderiv_A2_2, affEval] at hd
      simp at hd
      have hx : 2 * p 0 - (p 1 ^ 2 - 2 * p 1 - 1) = 0 := by linear_combination -(h1 - h2)
      have hfac : (p 1 - 1) * (p 1 + 1) * (p 1 ^ 2 - 4 * p 1 + 7) = 0 := by
        linear_combination 4 * h1 - (2 * p 0 + p 1 ^ 2 - 2 * p 1 - 1) * hx
      rcases mul_eq_zero.mp hfac with h12 | hq
      · rcases mul_eq_zero.mp h12 with hy | hy
        · have hx' : p 0 + 1 = 0 := by linear_combination (hx + (p 1 - 1) * hy) / 2
          have h4 : (4 : ℂ) = 0 := by linear_combination -hd + (4 - 4 * p 1) * hx'
          norm_num at h4
        · have hx' : p 0 - 1 = 0 := by linear_combination (hx + (p 1 - 3) * hy) / 2
          have h12' : (12 : ℂ) = 0 := by linear_combination hd - (4 - 4 * p 1) * hx' + 8 * hy
          norm_num at h12'
      · have hx' : p 0 - (p 1 - 4) = 0 := by linear_combination (hx + hq) / 2
        have h12' : (12 : ℂ) = 0 := by linear_combination hd - (4 - 4 * p 1) * hx' + 4 * hq
        norm_num at h12'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01 hi hj
    · exact h02 hi hj
    · exact jac_antisymm (h01 hj hi)
    · exact absurd rfl hij
    · exact h12 hi hj
    · exact jac_antisymm (h02 hj hi)
    · exact jac_antisymm (h12 hj hi)
    · exact absurd rfl hij

-- Section 3: Explicit 8-point combinatorial equivalence

private lemma aff_ext {p : AffinePoint} {a b : ℂ} (h0 : p 0 = a) (h1 : p 1 = b) :
    p = ![a, b] := by
  funext k
  fin_cases k
  · exact h0
  · exact h1

private lemma sqrt_sq_complex {r : ℝ} (hr : 0 ≤ r) : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]

private noncomputable def pts1 : Fin 8 → AffinePoint
  | ⟨0, _⟩ => ![1, 1]
  | ⟨1, _⟩ => ![-1, 1]
  | ⟨2, _⟩ => ![1, -1]
  | ⟨3, _⟩ => ![-1, -1]
  | ⟨4, _⟩ => ![(Real.sqrt (5 / 2 : ℝ) : ℂ), -(1 / 2 : ℂ)]
  | ⟨5, _⟩ => ![-(Real.sqrt (5 / 2 : ℝ) : ℂ), -(1 / 2 : ℂ)]
  | ⟨6, _⟩ => ![(Real.sqrt (2 : ℝ) : ℂ), 0]
  | ⟨7, _⟩ => ![-(Real.sqrt (2 : ℝ) : ℂ), 0]

private noncomputable def pts2 : Fin 8 → AffinePoint
  | ⟨0, _⟩ => ![-1, 1]
  | ⟨1, _⟩ => ![1, -1]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![-1, -1]
  | ⟨4, _⟩ => ![-2 + Complex.I, 1 + Complex.I]
  | ⟨5, _⟩ => ![-2 - Complex.I, 1 - Complex.I]
  | ⟨6, _⟩ => ![-2 + (Real.sqrt (3 : ℝ) : ℂ) * Complex.I, 2 + (Real.sqrt (3 : ℝ) : ℂ) * Complex.I]
  | ⟨7, _⟩ => ![-2 - (Real.sqrt (3 : ℝ) : ℂ) * Complex.I, 2 - (Real.sqrt (3 : ℝ) : ℂ) * Complex.I]

private def incTable (k : Fin 8) (i : Fin 3) : Bool :=
  match k.val with
  | 0 | 1 => true
  | 2 | 3 => i != 2
  | 4 | 5 => i != 1
  | _ => i != 0

private lemma incident_pts1 (k : Fin 8) (i : Fin 3) :
    Incident arrangementOne (pts1 k) i ↔ incTable k i = true := by
  have hs52 : ((Real.sqrt (5 : ℝ) : ℂ) / (Real.sqrt (2 : ℝ) : ℂ)) ^ 2 = (5 / 2 : ℂ) := by
    rw [div_pow, sqrt_sq_complex (by norm_num), sqrt_sq_complex (by norm_num)]
    norm_num
  have hs2 : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    have h := sqrt_sq_complex (show (0 : ℝ) ≤ 2 by norm_num)
    simpa using h
  fin_cases k <;> fin_cases i <;>
    simp [Incident, incTable, pts1, affEval_A1_0, affEval_A1_1, affEval_A1_2] <;>
    try norm_num
  · rw [hs52]; norm_num
  · rw [hs52]; norm_num
  · rw [hs52]; norm_num
  · rw [hs52]; norm_num
  · rw [hs52]; norm_num
  · rw [hs52]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num

private lemma incident_pts2 (k : Fin 8) (i : Fin 3) :
    Incident arrangementTwo (pts2 k) i ↔ incTable k i = true := by
  have hs3 : ((Real.sqrt (3 : ℝ) : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    have h := sqrt_sq_complex (show (0 : ℝ) ≤ 3 by norm_num)
    simpa using h
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases k <;> fin_cases i <;>
    simp [Incident, incTable, pts2, affEval_A2_0, affEval_A2_1, affEval_A2_2] <;>
    try norm_num
  · linear_combination 3 * hI
  · intro h
    have hre := congrArg Complex.re h
    simp [Complex.I_re, Complex.I_im, pow_two] at hre
    linarith
  · linear_combination hI
  · linear_combination 3 * hI
  · intro h
    have hre := congrArg Complex.re h
    simp [Complex.I_re, Complex.I_im, pow_two] at hre
    linarith
  · linear_combination hI
  · intro h
    have him := congrArg Complex.im h
    simp [Complex.I_re, Complex.I_im, pow_two] at him
    linarith
  · linear_combination 2 * (Real.sqrt 3 : ℂ) ^ 2 * hI - 2 * hs3
  · linear_combination (Real.sqrt 3 : ℂ) ^ 2 * hI - hs3
  · intro h
    have him := congrArg Complex.im h
    simp [Complex.I_re, Complex.I_im, pow_two] at him
    linarith
  · linear_combination 2 * (Real.sqrt 3 : ℂ) ^ 2 * hI - 2 * hs3
  · linear_combination (Real.sqrt 3 : ℂ) ^ 2 * hI - hs3

private lemma pts1_mem (k : Fin 8) :
    ∃ i j : Fin 3, i ≠ j ∧ Incident arrangementOne (pts1 k) i ∧ Incident arrangementOne (pts1 k) j := by
  fin_cases k
  · exact ⟨0, 1, by decide, (incident_pts1 0 0).mpr rfl, (incident_pts1 0 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts1 1 0).mpr rfl, (incident_pts1 1 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts1 2 0).mpr rfl, (incident_pts1 2 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts1 3 0).mpr rfl, (incident_pts1 3 1).mpr rfl⟩
  · exact ⟨0, 2, by decide, (incident_pts1 4 0).mpr rfl, (incident_pts1 4 2).mpr rfl⟩
  · exact ⟨0, 2, by decide, (incident_pts1 5 0).mpr rfl, (incident_pts1 5 2).mpr rfl⟩
  · exact ⟨1, 2, by decide, (incident_pts1 6 1).mpr rfl, (incident_pts1 6 2).mpr rfl⟩
  · exact ⟨1, 2, by decide, (incident_pts1 7 1).mpr rfl, (incident_pts1 7 2).mpr rfl⟩

private lemma pts2_mem (k : Fin 8) :
    ∃ i j : Fin 3, i ≠ j ∧ Incident arrangementTwo (pts2 k) i ∧ Incident arrangementTwo (pts2 k) j := by
  fin_cases k
  · exact ⟨0, 1, by decide, (incident_pts2 0 0).mpr rfl, (incident_pts2 0 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts2 1 0).mpr rfl, (incident_pts2 1 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts2 2 0).mpr rfl, (incident_pts2 2 1).mpr rfl⟩
  · exact ⟨0, 1, by decide, (incident_pts2 3 0).mpr rfl, (incident_pts2 3 1).mpr rfl⟩
  · exact ⟨0, 2, by decide, (incident_pts2 4 0).mpr rfl, (incident_pts2 4 2).mpr rfl⟩
  · exact ⟨0, 2, by decide, (incident_pts2 5 0).mpr rfl, (incident_pts2 5 2).mpr rfl⟩
  · exact ⟨1, 2, by decide, (incident_pts2 6 1).mpr rfl, (incident_pts2 6 2).mpr rfl⟩
  · exact ⟨1, 2, by decide, (incident_pts2 7 1).mpr rfl, (incident_pts2 7 2).mpr rfl⟩

private lemma pts1_injective : Function.Injective pts1 := by
  intro a b h
  have h0 : (pts1 a 0).re = (pts1 b 0).re := congrArg (fun f => (f 0).re) h
  have h1 : (pts1 a 1).re = (pts1 b 1).re := congrArg (fun f => (f 1).re) h
  have hs52 : (0 : ℝ) < Real.sqrt 5 / Real.sqrt 2 := by positivity
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [pts1] at h0 h1; try linarith)

private lemma pts2_injective : Function.Injective pts2 := by
  intro a b h
  have h0r : (pts2 a 0).re = (pts2 b 0).re := congrArg (fun f => (f 0).re) h
  have h1r : (pts2 a 1).re = (pts2 b 1).re := congrArg (fun f => (f 1).re) h
  have h1i : (pts2 a 1).im = (pts2 b 1).im := congrArg (fun f => (f 1).im) h
  have hs3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [pts2] at h0r h1r h1i; try linarith)

private lemma pts1_surjective (p : SingularPoint arrangementOne) :
    ∃ k : Fin 8, pts1 k = p.val := by
  rcases p with ⟨p, i, j, hij, hi, hj⟩
  have h01 : Incident arrangementOne p 0 → Incident arrangementOne p 1 → ∃ k : Fin 8, pts1 k = p := by
    intro h0 h1
    rw [Incident, affEval_A1_0] at h0
    rw [Incident, affEval_A1_1] at h1
    have hy2 : p 1 ^ 2 = 1 ^ 2 := by linear_combination h0 - h1
    have hx2 : p 0 ^ 2 = 1 ^ 2 := by linear_combination 2 * h1 - h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
    · exact ⟨0, (aff_ext hx hy).symm⟩
    · exact ⟨1, (aff_ext hx hy).symm⟩
    · exact ⟨2, (aff_ext hx hy).symm⟩
    · exact ⟨3, (aff_ext hx hy).symm⟩
  have h02 : Incident arrangementOne p 0 → Incident arrangementOne p 2 → ∃ k : Fin 8, pts1 k = p := by
    intro h0 h2
    rw [Incident, affEval_A1_0] at h0
    rw [Incident, affEval_A1_2] at h2
    have hfac : (2 * p 1 + 1) * (p 1 - 1) = 0 := by linear_combination h0 - h2
    rcases mul_eq_zero.mp hfac with hy | hy
    · have hy' : p 1 = -(1 / 2 : ℂ) := by linear_combination hy / 2
      have hs52 : ((Real.sqrt (5 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = (5 / 2 : ℂ) := by
        simpa using sqrt_sq_complex (show (0 : ℝ) ≤ 5 / 2 by norm_num)
      have hx2 : p 0 ^ 2 = ((Real.sqrt (5 / 2 : ℝ) : ℂ)) ^ 2 := by
        rw [hs52]; linear_combination h2 - hy'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
      · exact ⟨4, (aff_ext hx hy').symm⟩
      · exact ⟨5, (aff_ext hx hy').symm⟩
    · have hy' : p 1 = 1 := by linear_combination hy
      have hx2 : p 0 ^ 2 = 1 ^ 2 := by linear_combination h2 - hy'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
      · exact ⟨0, (aff_ext hx hy').symm⟩
      · exact ⟨1, (aff_ext hx hy').symm⟩
  have h12 : Incident arrangementOne p 1 → Incident arrangementOne p 2 → ∃ k : Fin 8, pts1 k = p := by
    intro h1 h2
    rw [Incident, affEval_A1_1] at h1
    rw [Incident, affEval_A1_2] at h2
    have hfac : p 1 * (p 1 - 1) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hfac with hy | hy
    · have hs2 : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
        simpa using sqrt_sq_complex (show (0 : ℝ) ≤ 2 by norm_num)
      have hx2 : p 0 ^ 2 = ((Real.sqrt (2 : ℝ) : ℂ)) ^ 2 := by
        rw [hs2]; linear_combination h2 - hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
      · exact ⟨6, (aff_ext hx hy).symm⟩
      · exact ⟨7, (aff_ext hx hy).symm⟩
    · have hy' : p 1 = 1 := by linear_combination hy
      have hx2 : p 0 ^ 2 = 1 ^ 2 := by linear_combination h2 - hy'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
      · exact ⟨0, (aff_ext hx hy').symm⟩
      · exact ⟨1, (aff_ext hx hy').symm⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 hi hj
  · exact h02 hi hj
  · exact h01 hj hi
  · exact absurd rfl hij
  · exact h12 hi hj
  · exact h02 hj hi
  · exact h12 hj hi
  · exact absurd rfl hij

private lemma pts2_surjective (p : SingularPoint arrangementTwo) :
    ∃ k : Fin 8, pts2 k = p.val := by
  rcases p with ⟨p, i, j, hij, hi, hj⟩
  have h01 : Incident arrangementTwo p 0 → Incident arrangementTwo p 1 → ∃ k : Fin 8, pts2 k = p := by
    intro h0 h1
    rw [Incident, affEval_A2_0] at h0
    rw [Incident, affEval_A2_1] at h1
    have hy2 : p 1 ^ 2 = 1 ^ 2 := by linear_combination h0 - h1
    have hx2 : p 0 ^ 2 = 1 ^ 2 := by linear_combination 2 * h1 - h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
    · exact ⟨2, (aff_ext hx hy).symm⟩
    · exact ⟨0, (aff_ext hx hy).symm⟩
    · exact ⟨1, (aff_ext hx hy).symm⟩
    · exact ⟨3, (aff_ext hx hy).symm⟩
  have h02 : Incident arrangementTwo p 0 → Incident arrangementTwo p 2 → ∃ k : Fin 8, pts2 k = p := by
    intro h0 h2
    rw [Incident, affEval_A2_0] at h0
    rw [Incident, affEval_A2_2] at h2
    have hx : p 0 - (p 1 ^ 2 - p 1 - 1) = 0 := by linear_combination -(h0 - h2) / 2
    have hfac : (p 1 - 1) * (p 1 + 1) * (p 1 ^ 2 - 2 * p 1 + 2) = 0 := by
      linear_combination h0 - (p 0 + p 1 ^ 2 - p 1 - 1) * hx
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with hy | hy
      · have hy' : p 1 = 1 := by linear_combination hy
        have hx' : p 0 = -1 := by linear_combination hx + p 1 * hy
        exact ⟨0, (aff_ext hx' hy').symm⟩
      · have hy' : p 1 = -1 := by linear_combination hy
        have hx' : p 0 = 1 := by linear_combination hx + (p 1 - 2) * hy
        exact ⟨1, (aff_ext hx' hy').symm⟩
    · have hy2 : (p 1 - 1) ^ 2 = Complex.I ^ 2 := by
        rw [Complex.I_sq]; linear_combination hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
      · have hy' : p 1 = 1 + Complex.I := by linear_combination hy
        have hx' : p 0 = -2 + Complex.I := by linear_combination hx + hq + hy'
        exact ⟨4, (aff_ext hx' hy').symm⟩
      · have hy' : p 1 = 1 - Complex.I := by linear_combination hy
        have hx' : p 0 = -2 - Complex.I := by linear_combination hx + hq + hy'
        exact ⟨5, (aff_ext hx' hy').symm⟩
  have h12 : Incident arrangementTwo p 1 → Incident arrangementTwo p 2 → ∃ k : Fin 8, pts2 k = p := by
    intro h1 h2
    rw [Incident, affEval_A2_1] at h1
    rw [Incident, affEval_A2_2] at h2
    have hx : 2 * p 0 - (p 1 ^ 2 - 2 * p 1 - 1) = 0 := by linear_combination -(h1 - h2)
    have hfac : (p 1 - 1) * (p 1 + 1) * (p 1 ^ 2 - 4 * p 1 + 7) = 0 := by
      linear_combination 4 * h1 - (2 * p 0 + p 1 ^ 2 - 2 * p 1 - 1) * hx
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with hy | hy
      · have hy' : p 1 = 1 := by linear_combination hy
        have hx' : p 0 = -1 := by linear_combination (hx + (p 1 - 1) * hy) / 2
        exact ⟨0, (aff_ext hx' hy').symm⟩
      · have hy' : p 1 = -1 := by linear_combination hy
        have hx' : p 0 = 1 := by linear_combination (hx + (p 1 - 3) * hy) / 2
        exact ⟨1, (aff_ext hx' hy').symm⟩
    · have hs3 : ((Real.sqrt (3 : ℝ) : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
        simpa using sqrt_sq_complex (show (0 : ℝ) ≤ 3 by norm_num)
      have hy2 : (p 1 - 2) ^ 2 = ((Real.sqrt (3 : ℝ) : ℂ) * Complex.I) ^ 2 := by
        rw [mul_pow, hs3, Complex.I_sq]; linear_combination hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
      · have hy' : p 1 = 2 + (Real.sqrt (3 : ℝ) : ℂ) * Complex.I := by linear_combination hy
        have hx' : p 0 = -2 + (Real.sqrt (3 : ℝ) : ℂ) * Complex.I := by
          linear_combination (hx + hq) / 2 + hy'
        exact ⟨6, (aff_ext hx' hy').symm⟩
      · have hy' : p 1 = 2 - (Real.sqrt (3 : ℝ) : ℂ) * Complex.I := by linear_combination hy
        have hx' : p 0 = -2 - (Real.sqrt (3 : ℝ) : ℂ) * Complex.I := by
          linear_combination (hx + hq) / 2 + hy'
        exact ⟨7, (aff_ext hx' hy').symm⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 hi hj
  · exact h02 hi hj
  · exact h01 hj hi
  · exact absurd rfl hij
  · exact h12 hi hj
  · exact h02 hj hi
  · exact h12 hj hi
  · exact absurd rfl hij

private lemma combinatorial_equiv :
    ∃ (σ : Equiv.Perm (Fin 3))
      (e : SingularPoint arrangementOne ≃ SingularPoint arrangementTwo),
      ∀ (p : SingularPoint arrangementOne) (i : Fin 3),
        Incident arrangementOne p.val i ↔ Incident arrangementTwo (e p).val (σ i) := by
  let f1 : Fin 8 → SingularPoint arrangementOne := fun k => ⟨pts1 k, pts1_mem k⟩
  let f2 : Fin 8 → SingularPoint arrangementTwo := fun k => ⟨pts2 k, pts2_mem k⟩
  have hf1 : Function.Bijective f1 := by
    refine ⟨fun a b h => pts1_injective (congrArg Subtype.val h), fun p => ?_⟩
    rcases pts1_surjective p with ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  have hf2 : Function.Bijective f2 := by
    refine ⟨fun a b h => pts2_injective (congrArg Subtype.val h), fun p => ?_⟩
    rcases pts2_surjective p with ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  let e1 : Fin 8 ≃ SingularPoint arrangementOne := Equiv.ofBijective f1 hf1
  let e2 : Fin 8 ≃ SingularPoint arrangementTwo := Equiv.ofBijective f2 hf2
  refine ⟨Equiv.refl (Fin 3), e1.symm.trans e2, fun p i => ?_⟩
  obtain ⟨k, rfl⟩ := e1.surjective p
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  change Incident arrangementOne (pts1 k) i ↔ Incident arrangementTwo (pts2 k) i
  rw [incident_pts1, incident_pts2]

-- Section 4: Monomial basis and polynomial-to-matrix bridge

private noncomputable def mkMon (a b c : Nat) : Coordinates →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

private lemma mkMon_apply_0 (a b c : Nat) : mkMon a b c 0 = a := rfl
private lemma mkMon_apply_1 (a b c : Nat) : mkMon a b c 1 = b := rfl
private lemma mkMon_apply_2 (a b c : Nat) : mkMon a b c 2 = c := rfl

private lemma mkMon_eq_iff (a b c : Nat) (m : Coordinates →₀ ℕ) :
    mkMon a b c = m ↔ a = m 0 ∧ b = m 1 ∧ c = m 2 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

private lemma degree_eq_sum (m : Coordinates →₀ ℕ) :
    Finsupp.degree m = m 0 + m 1 + m 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_three]

private lemma degree_mkMon (a b c : Nat) : Finsupp.degree (mkMon a b c) = a + b + c := by
  rw [degree_eq_sum]
  rfl

private lemma monomial_mkMon (a b c : Nat) :
    monomial (mkMon a b c) (1 : ℂ) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [mkMon_apply_0, mkMon_apply_1, mkMon_apply_2]


private def mon3Triple (k : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (0, 0, 3)
  | 1 => (0, 1, 2)
  | 2 => (0, 2, 1)
  | 3 => (0, 3, 0)
  | 4 => (1, 0, 2)
  | 5 => (1, 1, 1)
  | 6 => (1, 2, 0)
  | 7 => (2, 0, 1)
  | 8 => (2, 1, 0)
  | _ => (3, 0, 0)


private noncomputable def mon3 (j : Fin 10) : Coordinates →₀ ℕ :=
  let (a, b, c) := mon3Triple j.val
  mkMon a b c

private lemma mon3_degree (j : Fin 10) : Finsupp.degree (mon3 j) = 3 := by
  fin_cases j <;> simp [mon3, mon3Triple, degree_mkMon]

private lemma mon3_injective : Function.Injective mon3 := by
  intro i j h
  have h0 : mon3 i 0 = mon3 j 0 := congrArg (fun f => f 0) h
  have h1 : mon3 i 1 = mon3 j 1 := congrArg (fun f => f 1) h
  have h2 : mon3 i 2 = mon3 j 2 := congrArg (fun f => f 2) h
  fin_cases i <;> fin_cases j <;>
    simp [mon3, mon3Triple, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2] at h0 h1 h2 ⊢

private lemma mon3_surjective_of_degree_three (m : Coordinates →₀ ℕ)
    (hm : Finsupp.degree m = 3) : ∃ j : Fin 10, mon3 j = m := by
  rw [degree_eq_sum] at hm
  have h0 : m 0 ≤ 3 := by omega
  have h1 : m 1 ≤ 3 := by omega
  interval_cases hm0 : m 0 <;> interval_cases hm1 : m 1
  · exact ⟨0, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨1, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨2, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨3, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨4, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨5, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨6, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · omega
  · exact ⟨7, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · exact ⟨8, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · omega
  · omega
  · exact ⟨9, (mkMon_eq_iff _ _ _ m).mpr ⟨hm0.symm, hm1.symm, by omega⟩⟩
  · omega
  · omega
  · omega

private lemma homogeneous_deg3_eq_sum (p : PlanePolynomial)
    (hp : p ∈ homogeneousSubmodule Coordinates ℂ 3) :
    p = ∑ j : Fin 10, C (coeff (mon3 j) p) * monomial (mon3 j) 1 := by
  rw [mem_homogeneousSubmodule] at hp
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases hd : Finsupp.degree m = 3
  · rcases mon3_surjective_of_degree_three m hd with ⟨j0, hj0⟩
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro j _ hne
      have : mon3 j ≠ m := fun h => hne (mon3_injective (h.trans hj0.symm))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · rw [hp.coeff_eq_zero hd]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : mon3 j ≠ m := fun h => hd (h ▸ mon3_degree j)
    simp [hne]

private lemma coeff_monomial_one_mul (s μ : Coordinates →₀ ℕ) (q : PlanePolynomial) :
    coeff μ (monomial s (1 : ℂ) * q) =
      if s 0 ≤ μ 0 ∧ s 1 ≤ μ 1 ∧ s 2 ≤ μ 2 then
        coeff (mkMon (μ 0 - s 0) (μ 1 - s 1) (μ 2 - s 2)) q
      else 0 := by
  rw [coeff_mul]
  split_ifs with hle
  · let r : Coordinates →₀ ℕ := mkMon (μ 0 - s 0) (μ 1 - s 1) (μ 2 - s 2)
    have hsr : s + r = μ := by
      ext k
      fin_cases k <;> simp [r, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2] <;> omega
    have hmem : (s, r) ∈ Finset.HasAntidiagonal.antidiagonal μ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hsr
    rw [Finset.sum_eq_single (s, r)]
    · simp [coeff_monomial]; rfl
    · intro x hx hne
      rw [coeff_monomial]
      split_ifs with hsx
      · exfalso
        apply hne
        have hxsum : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 = r := by
          have h0 := congrArg (fun f => f 0) hxsum
          have h1 := congrArg (fun f => f 1) hxsum
          have h2 := congrArg (fun f => f 2) hxsum
          simp only [Finsupp.add_apply, ← hsx] at h0 h1 h2
          ext k
          fin_cases k <;> simp [r, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2] <;> omega
        exact Prod.ext hsx.symm hx2
      · simp
    · intro h; exact absurd hmem h
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_monomial]
    split_ifs with hsx
    · exfalso
      apply hle
      have hxsum : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h0 := congrArg (fun f => f 0) hxsum
      have h1 := congrArg (fun f => f 1) hxsum
      have h2 := congrArg (fun f => f 2) hxsum
      simp only [Finsupp.add_apply, ← hsx] at h0 h1 h2
      omega
    · simp

private noncomputable def polyOfTerms (ts : List (Nat × Nat × Nat × Int)) : PlanePolynomial :=
  (ts.map fun t => C (t.2.2.2 : ℂ) * monomial (mkMon t.1 t.2.1 t.2.2.1) 1).sum

private def coeffOfTerms : List (Nat × Nat × Nat × Int) → Nat → Nat → Nat → Int
  | [], _, _, _ => 0
  | (a', b', c', v) :: rest, a, b, c =>
    (if a' == a && b' == b && c' == c then v else 0) + coeffOfTerms rest a b c

private lemma coeff_polyOfTerms (ts : List (Nat × Nat × Nat × Int)) (m : Coordinates →₀ ℕ) :
    coeff m (polyOfTerms ts) = (coeffOfTerms ts (m 0) (m 1) (m 2) : ℂ) := by
  induction ts with
  | nil => simp [polyOfTerms, coeffOfTerms]
  | cons t rest ih =>
    rcases t with ⟨a', b', c', v⟩
    simp only [polyOfTerms, List.map_cons, List.sum_cons, coeffOfTerms, Int.cast_add]
    rw [coeff_add, coeff_C_mul, coeff_monomial, ← polyOfTerms, ih]
    congr 1
    by_cases h : mkMon a' b' c' = m
    · rw [mkMon_eq_iff] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hm : mkMon (m 0) (m 1) (m 2) = m := (mkMon_eq_iff _ _ _ m).mpr ⟨rfl, rfl, rfl⟩
      simp [hm]
    · have h' : ¬ (a' = m 0 ∧ b' = m 1 ∧ c' = m 2) := fun hc => h ((mkMon_eq_iff _ _ _ m).mpr hc)
      have hb : (a' == m 0 && b' == m 1 && c' == m 2) = false := by
        cases h0 : (a' == m 0) <;> cases h1 : (b' == m 1) <;> cases h2 : (c' == m 2) <;> simp_all
      simp [h, hb]

private lemma isHomogeneous_polyOfTerms (d : Nat) (ts : List (Nat × Nat × Nat × Int))
    (hdeg : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2.1 = d) :
    (polyOfTerms ts).IsHomogeneous d := by
  induction ts with
  | nil =>
    simp [polyOfTerms]
    exact isHomogeneous_zero Coordinates ℂ d
  | cons t rest ih =>
    rcases t with ⟨a', b', c', v⟩
    simp only [polyOfTerms, List.map_cons, List.sum_cons]
    have ht : (C (v : ℂ) * monomial (mkMon a' b' c') 1).IsHomogeneous d := by
      have h1 : (monomial (mkMon a' b' c') (v : ℂ)).IsHomogeneous d := by
        apply isHomogeneous_monomial
        rw [degree_mkMon]
        exact hdeg (a', b', c', v) List.mem_cons_self
      rwa [show C (v : ℂ) * monomial (mkMon a' b' c') (1 : ℂ) = monomial (mkMon a' b' c') (v : ℂ) by
        rw [C_mul_monomial, mul_one]]
    exact ht.add (ih fun x hx => hdeg x (List.mem_cons_of_mem _ hx))

-- Section 5: Generic ZMod 5 matrix-inverse verification engine

private def dotMod5 : List Nat → List Nat → Nat → Nat
  | [], _, acc => acc % 5
  | _, [], acc => acc % 5
  | a :: as, b :: bs, acc => dotMod5 as bs (acc + a * b)

private def checkRow (rowL : List Nat) (i : Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | colM :: cols, j =>
    (dotMod5 rowL colM 0 == if i == j then 1 else 0) && checkRow rowL i cols (j + 1)

private def checkMat (Mcols : List (List Nat)) : List (List Nat) → Nat → Bool
  | [], _ => true
  | rowL :: rows, i => checkRow rowL i Mcols 0 && checkMat Mcols rows (i + 1)

private def checkMatchCol (n : Nat) (M : Nat → Nat → Int) (j : Nat) : List Nat → Nat → Bool
  | [], k => k == n
  | x :: xs, k => ((M k j).emod 5).toNat == x && checkMatchCol n M j xs (k + 1)

private def checkMatchMat (n : Nat) (M : Nat → Nat → Int) : List (List Nat) → Nat → Bool
  | [], j => j == n
  | col :: cols, j => checkMatchCol n M j col 0 && checkMatchMat n M cols (j + 1)

private def checkRowLens (n : Nat) : List (List Nat) → Nat → Bool
  | [], k => k == n
  | r :: rs, k => r.length == n && checkRowLens n rs (k + 1)

private lemma int_emod5_toNat_cast (z : Int) :
    ((((z.emod 5).toNat : Nat) : ZMod 5)) = (z : ZMod 5) := by
  have hnn : (0 : Int) ≤ z.emod 5 := Int.emod_nonneg z (by decide : (5 : Int) ≠ 0)
  have hdiv : 5 * (z / 5) + z.emod 5 = z := by
    change 5 * (z / 5) + z % 5 = z
    omega
  have hcast := congrArg (Int.cast : Int → ZMod 5) hdiv
  simp only [Int.cast_add, Int.cast_mul] at hcast
  have h5 : ((5 : Int) : ZMod 5) = 0 := by decide
  rw [h5, zero_mul, zero_add] at hcast
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  exact hcast

private lemma checkMatchCol_spec (n : Nat) (M : Nat → Nat → Int) (j : Nat) :
    ∀ (xs : List Nat) (k : Nat),
      checkMatchCol n M j xs k = true →
      xs.length + k = n ∧ ∀ t : Nat, t < xs.length →
        ((xs.getD t 0 : Nat) : ZMod 5) = (M (k + t) j : ZMod 5) := by
  intro xs
  induction xs with
  | nil =>
    intro k h
    simp only [checkMatchCol, beq_iff_eq] at h
    exact ⟨by simp [h], fun t ht => by simp at ht⟩
  | cons x xs ih =>
    intro k h
    simp only [checkMatchCol, Bool.and_eq_true, beq_iff_eq] at h
    rcases ih (k + 1) h.2 with ⟨hlen, hget⟩
    refine ⟨by simp; omega, fun t ht => ?_⟩
    cases t with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      rw [← h.1, int_emod5_toNat_cast]
    | succ t =>
      simp only [List.getD_cons_succ]
      have := hget t (by simp at ht; omega)
      rwa [show k + 1 + t = k + (t + 1) by omega] at this

private lemma checkMatchMat_spec (n : Nat) (M : Nat → Nat → Int) :
    ∀ (cols : List (List Nat)) (j : Nat),
      checkMatchMat n M cols j = true →
      cols.length + j = n ∧ ∀ t : Nat, t < cols.length →
        (cols.getD t []).length = n ∧
        ∀ k : Nat, k < n → (((cols.getD t []).getD k 0 : Nat) : ZMod 5) = (M k (j + t) : ZMod 5) := by
  intro cols
  induction cols with
  | nil =>
    intro j h
    simp only [checkMatchMat, beq_iff_eq] at h
    exact ⟨by simp [h], fun t ht => by simp at ht⟩
  | cons col cols ih =>
    intro j h
    simp only [checkMatchMat, Bool.and_eq_true] at h
    rcases checkMatchCol_spec n M j col 0 h.1 with ⟨hclen, hcget⟩
    rcases ih (j + 1) h.2 with ⟨hlen, hget⟩
    refine ⟨by simp; omega, fun t ht => ?_⟩
    cases t with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      refine ⟨by omega, fun k hk => ?_⟩
      simpa using hcget k (by omega)
    | succ t =>
      simp only [List.getD_cons_succ]
      have := hget t (by simp at ht; omega)
      rwa [show j + 1 + t = j + (t + 1) by omega] at this

private lemma checkRowLens_spec (n : Nat) :
    ∀ (rows : List (List Nat)) (k : Nat),
      checkRowLens n rows k = true →
      rows.length + k = n ∧ ∀ t : Nat, t < rows.length → (rows.getD t []).length = n := by
  intro rows
  induction rows with
  | nil =>
    intro k h
    simp only [checkRowLens, beq_iff_eq] at h
    exact ⟨by simp [h], fun t ht => by simp at ht⟩
  | cons r rs ih =>
    intro k h
    simp only [checkRowLens, Bool.and_eq_true, beq_iff_eq] at h
    rcases ih (k + 1) h.2 with ⟨hlen, hget⟩
    refine ⟨by simp; omega, fun t ht => ?_⟩
    cases t with
    | zero => simpa using h.1
    | succ t =>
      simp only [List.getD_cons_succ]
      exact hget t (by simp at ht; omega)

private lemma dotMod5_spec :
    ∀ (as bs : List Nat) (acc : Nat), as.length = bs.length →
      ((dotMod5 as bs acc : Nat) : ZMod 5) =
        (acc : ZMod 5) +
          ∑ k ∈ Finset.range as.length,
            ((as.getD k 0 : Nat) : ZMod 5) * ((bs.getD k 0 : Nat) : ZMod 5) := by
  intro as
  induction as with
  | nil =>
    intro bs acc _
    simp [dotMod5, ZMod.natCast_mod]
  | cons a as ih =>
    intro bs acc hlen
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [dotMod5, ih bs (acc + a * b) hlen]
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
      push_cast
      ring

private lemma checkRow_spec (rowL : List Nat) (i : Nat) :
    ∀ (cols : List (List Nat)) (j0 : Nat),
      checkRow rowL i cols j0 = true →
      ∀ t : Nat, t < cols.length →
        dotMod5 rowL (cols.getD t []) 0 = if i == j0 + t then 1 else 0 := by
  intro cols
  induction cols with
  | nil => intro j0 _ t ht; simp at ht
  | cons c cs ih =>
    intro j0 h t ht
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero => simpa using h.1
    | succ t =>
      simp only [List.getD_cons_succ]
      have := ih (j0 + 1) h.2 t (by simp at ht; omega)
      rwa [show j0 + 1 + t = j0 + (t + 1) by omega] at this

private lemma checkMat_spec (Mcols : List (List Nat)) :
    ∀ (rows : List (List Nat)) (i0 : Nat),
      checkMat Mcols rows i0 = true →
      ∀ s : Nat, s < rows.length →
        ∀ t : Nat, t < Mcols.length →
          dotMod5 (rows.getD s []) (Mcols.getD t []) 0 = if i0 + s == t then 1 else 0 := by
  intro rows
  induction rows with
  | nil => intro i0 _ s hs; simp at hs
  | cons r rs ih =>
    intro i0 h s hs t ht
    simp only [checkMat, Bool.and_eq_true] at h
    cases s with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      simpa using checkRow_spec r i0 Mcols 0 h.1 t ht
    | succ s =>
      simp only [List.getD_cons_succ]
      have := ih (i0 + 1) h.2 s (by simp at hs; omega) t ht
      rwa [show i0 + 1 + s = i0 + (s + 1) by omega] at this

private lemma matrix_det_ne_zero_of_mod5 {n : Nat}
    (M : Nat → Nat → Int)
    (Lrows Mcols : List (List Nat))
    (hlens : checkRowLens n Lrows 0 = true)
    (hmatch : checkMatchMat n M Mcols 0 = true)
    (hprod : checkMat Mcols Lrows 0 = true) :
    ((Matrix.of fun (i j : Fin n) => (M i.val j.val : ℂ)) : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
  let M_int : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => M i.val j.val
  let L_mat : Matrix (Fin n) (Fin n) (ZMod 5) :=
    Matrix.of fun i j => (((Lrows.getD i.val []).getD j.val 0 : Nat) : ZMod 5)
  have hmul : L_mat * (Int.castRingHom (ZMod 5)).mapMatrix M_int = 1 := by
    rcases checkRowLens_spec n Lrows 0 hlens with ⟨hLlen, hLrow⟩
    rcases checkMatchMat_spec n M Mcols 0 hmatch with ⟨hMlen, hMcol⟩
    have hLlen' : Lrows.length = n := by omega
    have hMlen' : Mcols.length = n := by omega
    ext i j
    rw [Matrix.mul_apply]
    simp only [L_mat, M_int, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    have hcolj := hMcol j.val (by omega)
    have hrowi := hLrow i.val (by omega)
    have hsum : (∑ k : Fin n, (((Lrows.getD i.val []).getD k.val 0 : Nat) : ZMod 5) *
        (M k.val j.val : ZMod 5)) =
        ∑ k ∈ Finset.range (Lrows.getD i.val []).length,
          (((Lrows.getD i.val []).getD k 0 : Nat) : ZMod 5) *
            (((Mcols.getD j.val []).getD k 0 : Nat) : ZMod 5) := by
      rw [hrowi, Fin.sum_univ_eq_sum_range
        (fun k => (((Lrows.getD i.val []).getD k 0 : Nat) : ZMod 5) * (M k j.val : ZMod 5))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkj := hcolj.2 k hk
      simp only [Nat.zero_add] at hkj
      rw [← hkj]
    rw [hsum]
    have hdot := dotMod5_spec (Lrows.getD i.val []) (Mcols.getD j.val []) 0 (by rw [hrowi, hcolj.1])
    simp only [Nat.cast_zero, zero_add] at hdot
    rw [← hdot]
    have hchk := checkMat_spec Mcols Lrows 0 hprod i.val (by omega) j.val (by omega)
    simp only [Nat.zero_add] at hchk
    rw [hchk]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hb : (i.val == j.val) = false := beq_false_of_ne hv
      simp [hij, hb]
  have hdet5 : ((Int.castRingHom (ZMod 5)).mapMatrix M_int).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact (by decide : (0 : ZMod 5) ≠ 1) h1
  have hdetZ : M_int.det ≠ 0 := by
    intro h0
    apply hdet5
    rw [← RingHom.map_det, h0, map_zero]
  have hmap : (Matrix.of fun (i j : Fin n) => (M i.val j.val : ℂ)) =
      (Int.castRingHom ℂ).mapMatrix M_int := by
    ext i j; simp [M_int]
  rw [hmap, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hdetZ

private lemma mulVec_eq_zero_of_det_ne_zero {n : Nat}
    (M : Matrix (Fin n) (Fin n) ℂ) (hdet : M.det ≠ 0)
    (v : Fin n → ℂ) (hv : M.mulVec v = 0) : v = 0 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have h1 := congrArg (M⁻¹).mulVec hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

-- Section 6: Explicit partial derivatives of prod A_j and ZMod 5 certificates


private def dF1Terms_0 : List (Nat × Nat × Nat × Int) :=
  [(1, 0, 4, (32 : Int)), (1, 1, 3, (-10 : Int)), (1, 2, 2, (-26 : Int)), (1, 3, 1, (6 : Int)), (1, 4, 0, (4 : Int)), (3, 0, 2, (-28 : Int)), (3, 1, 1, (4 : Int)), (3, 2, 0, (12 : Int)), (5, 0, 0, (6 : Int))]

private def dF1Terms_1 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 5, (6 : Int)), (0, 1, 4, (28 : Int)), (0, 2, 3, (-21 : Int)), (0, 3, 2, (-16 : Int)), (0, 4, 1, (10 : Int)), (2, 0, 3, (-5 : Int)), (2, 1, 2, (-26 : Int)), (2, 2, 1, (9 : Int)), (2, 3, 0, (8 : Int)), (4, 0, 1, (1 : Int)), (4, 1, 0, (6 : Int))]

private def dF1Terms_2 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 5, (-72 : Int)), (0, 1, 4, (30 : Int)), (0, 2, 3, (56 : Int)), (0, 3, 2, (-21 : Int)), (0, 4, 1, (-8 : Int)), (0, 5, 0, (2 : Int)), (2, 0, 3, (64 : Int)), (2, 1, 2, (-15 : Int)), (2, 2, 1, (-26 : Int)), (2, 3, 0, (3 : Int)), (4, 0, 1, (-14 : Int)), (4, 1, 0, (1 : Int))]

private def dF1Terms : Nat → List (Nat × Nat × Nat × Int)
  | 0 => dF1Terms_0
  | 1 => dF1Terms_1
  | _ => dF1Terms_2

private def dF2Terms_0 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 5, (12 : Int)), (0, 2, 3, (-14 : Int)), (0, 4, 1, (4 : Int)), (1, 0, 4, (22 : Int)), (1, 1, 3, (-20 : Int)), (1, 2, 2, (-20 : Int)), (1, 3, 1, (12 : Int)), (1, 4, 0, (4 : Int)), (2, 0, 3, (-30 : Int)), (2, 2, 1, (18 : Int)), (3, 0, 2, (-24 : Int)), (3, 1, 1, (8 : Int)), (3, 2, 0, (12 : Int)), (4, 0, 1, (10 : Int)), (5, 0, 0, (6 : Int))]

private def dF2Terms_1 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 5, (12 : Int)), (0, 1, 4, (14 : Int)), (0, 2, 3, (-42 : Int)), (0, 3, 2, (-8 : Int)), (0, 4, 1, (20 : Int)), (1, 1, 3, (-28 : Int)), (1, 3, 1, (16 : Int)), (2, 0, 3, (-10 : Int)), (2, 1, 2, (-20 : Int)), (2, 2, 1, (18 : Int)), (2, 3, 0, (8 : Int)), (3, 1, 1, (12 : Int)), (4, 0, 1, (2 : Int)), (4, 1, 0, (6 : Int))]

private def dF2Terms_2 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 5, (-36 : Int)), (0, 1, 4, (60 : Int)), (0, 2, 3, (28 : Int)), (0, 3, 2, (-42 : Int)), (0, 4, 1, (-4 : Int)), (0, 5, 0, (4 : Int)), (1, 0, 4, (60 : Int)), (1, 2, 2, (-42 : Int)), (1, 4, 0, (4 : Int)), (2, 0, 3, (44 : Int)), (2, 1, 2, (-30 : Int)), (2, 2, 1, (-20 : Int)), (2, 3, 0, (6 : Int)), (3, 0, 2, (-30 : Int)), (3, 2, 0, (6 : Int)), (4, 0, 1, (-12 : Int)), (4, 1, 0, (2 : Int)), (5, 0, 0, (2 : Int))]

private def dF2Terms : Nat → List (Nat × Nat × Nat × Int)
  | 0 => dF2Terms_0
  | 1 => dF2Terms_1
  | _ => dF2Terms_2

private lemma pderiv_prod_A1 (k : Coordinates) :
    pderiv k (∏ j : Fin 3, arrangementOne j) = polyOfTerms (dF1Terms k.val) := by
  rw [Fin.prod_univ_three, pderiv_mul, pderiv_mul]
  fin_cases k
  · rw [pderiv_A1_0, pderiv_A1_1, pderiv_A1_2]
    simp [arrangementOne, dF1Terms, dF1Terms_0, polyOfTerms, monomial_mkMon]
    ring
  · rw [pderiv_A1_0, pderiv_A1_1, pderiv_A1_2]
    simp [arrangementOne, dF1Terms, dF1Terms_1, polyOfTerms, monomial_mkMon]
    ring
  · rw [pderiv_A1_0, pderiv_A1_1, pderiv_A1_2]
    simp [arrangementOne, dF1Terms, dF1Terms_2, polyOfTerms, monomial_mkMon]
    ring

private lemma pderiv_prod_A2 (k : Coordinates) :
    pderiv k (∏ j : Fin 3, arrangementTwo j) = polyOfTerms (dF2Terms k.val) := by
  rw [Fin.prod_univ_three, pderiv_mul, pderiv_mul]
  fin_cases k
  · rw [pderiv_A2_0, pderiv_A2_1, pderiv_A1_0, pderiv_A1_1, pderiv_A2_2]
    simp [arrangementTwo, dF2Terms, dF2Terms_0, polyOfTerms, monomial_mkMon]
    ring
  · rw [pderiv_A2_0, pderiv_A2_1, pderiv_A1_0, pderiv_A1_1, pderiv_A2_2]
    simp [arrangementTwo, dF2Terms, dF2Terms_1, polyOfTerms, monomial_mkMon]
    ring
  · rw [pderiv_A2_0, pderiv_A2_1, pderiv_A1_0, pderiv_A1_1, pderiv_A2_2]
    simp [arrangementTwo, dF2Terms, dF2Terms_2, polyOfTerms, monomial_mkMon]
    ring

private def matEntry (terms : Nat → List (Nat × Nat × Nat × Int))
    (rowMon : Nat → Nat × Nat × Nat) (colOffset : Nat) (r c : Nat) : Int :=
  let (a, b, d) := rowMon r
  let col := c + colOffset
  let (pa, pb, pd) := mon3Triple (col % 10)
  if pa ≤ a ∧ pb ≤ b ∧ pd ≤ d then
    coeffOfTerms (terms (col / 10)) (a - pa) (b - pb) (d - pd)
  else 0

private lemma relationMap_coeff_eq_sum (A : Arrangement)
    (terms : Nat → List (Nat × Nat × Nat × Int))
    (hdF : ∀ k : Coordinates, pderiv k (∏ j : Fin 3, A j) = polyOfTerms (terms k.val))
    (g : Coordinates → homogeneousSubmodule Coordinates ℂ 3)
    (a b d : Nat) :
    coeff (mkMon a b d) (relationMap A 3 g) =
      ∑ col : Fin 30,
        (let (pa, pb, pd) := mon3Triple (col.val % 10)
         if pa ≤ a ∧ pb ≤ b ∧ pd ≤ d then
           (coeffOfTerms (terms (col.val / 10)) (a - pa) (b - pb) (d - pd) : ℂ)
         else 0) *
        coeff (mon3 ⟨col.val % 10, Nat.mod_lt _ (by omega)⟩)
          (g ⟨col.val / 10, by omega⟩ : PlanePolynomial) := by
  have hmap : relationMap A 3 g =
      ∑ k : Fin 3, ∑ m : Fin 10,
        C (coeff (mon3 m) (g k : PlanePolynomial)) * (monomial (mon3 m) 1 * polyOfTerms (terms k.val)) := by
    simp only [relationMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdF k]
    conv_lhs => rw [homogeneous_deg3_eq_sum (g k : PlanePolynomial) (g k).property]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hmap, coeff_sum]
  have hpair : (∑ k : Fin 3, coeff (mkMon a b d) (∑ m : Fin 10,
      C (coeff (mon3 m) (g k : PlanePolynomial)) * (monomial (mon3 m) 1 * polyOfTerms (terms k.val)))) =
      ∑ p : Fin 3 × Fin 10,
        coeff (mon3 p.2) (g p.1 : PlanePolynomial) *
          coeff (mkMon a b d) (monomial (mon3 p.2) 1 * polyOfTerms (terms p.1.val)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul]
  rw [hpair]
  let e : Fin 30 ≃ Fin 3 × Fin 10 :=
    { toFun := fun col => (⟨col.val / 10, by omega⟩, ⟨col.val % 10, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p => ⟨10 * p.1.val + p.2.val, by omega⟩
      left_inv := fun col => Fin.ext (by dsimp; omega)
      right_inv := fun p => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun col _ => ?_
  dsimp [e]
  rw [mul_comm]
  congr 1
  rw [coeff_monomial_one_mul]
  simp only [mon3, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2]
  split_ifs with hle
  · rw [coeff_polyOfTerms]
    simp [hle, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2]
  · simp [hle]


private def rows1Mon (k : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (0, 0, 8)
  | 1 => (0, 1, 7)
  | 2 => (0, 2, 6)
  | 3 => (0, 4, 4)
  | 4 => (0, 5, 3)
  | 5 => (0, 6, 2)
  | 6 => (0, 7, 1)
  | 7 => (0, 8, 0)
  | 8 => (1, 0, 7)
  | 9 => (1, 1, 6)
  | 10 => (1, 2, 5)
  | 11 => (1, 3, 4)
  | 12 => (1, 4, 3)
  | 13 => (1, 6, 1)
  | 14 => (1, 7, 0)
  | 15 => (2, 0, 6)
  | 16 => (2, 1, 5)
  | 17 => (2, 6, 0)
  | 18 => (3, 0, 5)
  | 19 => (3, 1, 4)
  | 20 => (3, 5, 0)
  | 21 => (4, 4, 0)
  | 22 => (5, 3, 0)
  | 23 => (6, 0, 2)
  | 24 => (6, 1, 1)
  | 25 => (6, 2, 0)
  | 26 => (7, 0, 1)
  | 27 => (7, 1, 0)
  | _ => (8, 0, 0)


private def rows2Mon (k : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (0, 0, 8)
  | 1 => (0, 1, 7)
  | 2 => (0, 2, 6)
  | 3 => (0, 4, 4)
  | 4 => (0, 5, 3)
  | 5 => (0, 6, 2)
  | 6 => (0, 7, 1)
  | 7 => (0, 8, 0)
  | 8 => (1, 0, 7)
  | 9 => (1, 1, 6)
  | 10 => (1, 6, 1)
  | 11 => (1, 7, 0)
  | 12 => (2, 0, 6)
  | 13 => (2, 1, 5)
  | 14 => (2, 6, 0)
  | 15 => (3, 0, 5)
  | 16 => (3, 1, 4)
  | 17 => (3, 5, 0)
  | 18 => (4, 0, 4)
  | 19 => (4, 1, 3)
  | 20 => (4, 4, 0)
  | 21 => (5, 0, 3)
  | 22 => (5, 1, 2)
  | 23 => (5, 3, 0)
  | 24 => (6, 0, 2)
  | 25 => (6, 1, 1)
  | 26 => (6, 2, 0)
  | 27 => (7, 0, 1)
  | 28 => (7, 1, 0)
  | _ => (8, 0, 0)


private def L1Rows : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 3, 3, 0, 0, 0, 4, 0, 1, 0, 3, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 1, 2, 4, 2, 0, 0, 0, 1, 2, 2, 0, 2, 0, 0, 0, 3, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 4, 3, 1, 0, 0, 0, 3, 4, 3, 0, 1, 0, 0, 0, 4, 3, 0],
  [1, 2, 0, 2, 3, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 3, 2, 3, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 4, 2, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 3, 2, 3, 0, 0, 0, 3, 0, 4, 2, 2, 0, 0, 3],
  [4, 4, 1, 2, 4, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 4, 1, 3, 0, 0, 0, 2, 3, 0, 0, 3, 0, 0, 0, 2, 3, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 4, 1, 3, 0, 0, 0, 2, 3, 0, 0, 3, 0, 0, 0, 1, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [3, 0, 2, 1, 1, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 4, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 2, 1, 0, 3, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, 4, 1, 2, 4, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 3, 0, 4, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 1, 0, 0, 0, 0, 2, 3, 0, 0, 4, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 3, 3, 4, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 4, 0],
  [4, 4, 2, 0, 2, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 3, 4, 1, 0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 3, 1, 2, 0, 0, 0, 1, 3, 3, 0, 1, 0, 0, 0, 3, 0, 0],
  [1, 0, 1, 3, 3, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 2, 3, 1, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 4, 0, 2, 3, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 2, 4, 1, 0, 0, 0, 4, 2, 4, 0, 3, 0, 0, 0, 2, 4, 0],
  [0, 4, 3, 3, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 0, 3, 0, 2, 2, 0, 0, 0, 1],
  [1, 1, 4, 3, 1, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 3, 3, 0, 0, 0, 0, 2, 4, 2, 0, 1, 0, 0, 0, 1, 2, 0]
]


private def M1Cols : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 4, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 4, 2, 0, 0, 1],
  [1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 3, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 3, 0, 0, 0, 1, 1, 0],
  [3, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 3, 0, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 3, 1, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 2, 2, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 3, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 3, 0, 0, 0, 1, 1, 0]
]


private def L2Rows : List (List Nat) := [
  [2, 2, 1, 3, 2, 3, 0, 4, 2, 1, 2, 4, 3, 3, 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 3, 4, 4, 2, 0, 3],
  [2, 4, 4, 1, 2, 4, 4, 2, 1, 1, 0, 4, 1, 1, 1, 2, 4, 4, 3, 2, 4, 2, 4, 3, 2, 4, 3, 0, 4, 4],
  [3, 3, 0, 2, 2, 4, 4, 1, 1, 2, 2, 3, 0, 2, 3, 3, 4, 4, 0, 0, 2, 4, 3, 3, 3, 2, 1, 1, 3, 0],
  [3, 3, 4, 3, 4, 3, 2, 4, 3, 3, 3, 3, 2, 4, 4, 2, 0, 4, 4, 1, 0, 0, 2, 3, 3, 0, 2, 1, 3, 1],
  [3, 0, 2, 2, 0, 4, 1, 2, 1, 1, 2, 0, 2, 2, 4, 1, 4, 3, 2, 4, 0, 4, 4, 1, 1, 0, 1, 3, 0, 1],
  [4, 3, 1, 1, 0, 1, 1, 3, 3, 1, 2, 0, 3, 4, 3, 2, 3, 3, 0, 4, 3, 0, 4, 1, 1, 2, 4, 3, 3, 4],
  [1, 1, 4, 1, 2, 1, 3, 1, 2, 0, 3, 1, 3, 3, 4, 1, 0, 4, 1, 0, 3, 0, 0, 3, 4, 4, 2, 2, 2, 4],
  [1, 1, 3, 0, 2, 0, 2, 0, 2, 2, 1, 4, 2, 1, 4, 1, 3, 3, 1, 3, 1, 1, 3, 1, 2, 1, 3, 0, 0, 1],
  [4, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 3, 0, 3, 4, 0, 0, 2, 0, 3, 0, 0, 3, 2, 0, 4, 2, 0],
  [0, 4, 2, 1, 4, 1, 0, 3, 2, 2, 4, 3, 1, 1, 0, 0, 4, 4, 0, 1, 3, 3, 3, 3, 1, 3, 3, 1, 0, 3],
  [3, 3, 0, 3, 3, 4, 3, 2, 0, 2, 4, 1, 0, 3, 2, 2, 0, 2, 0, 4, 1, 0, 3, 4, 3, 1, 4, 2, 0, 3],
  [0, 1, 3, 4, 1, 0, 2, 0, 4, 0, 0, 2, 1, 3, 3, 0, 4, 2, 1, 2, 2, 1, 0, 4, 3, 2, 4, 2, 0, 3],
  [4, 3, 4, 2, 1, 1, 2, 1, 0, 4, 4, 3, 4, 1, 0, 1, 1, 4, 3, 2, 3, 1, 1, 3, 3, 3, 3, 1, 3, 2],
  [1, 1, 4, 1, 2, 1, 3, 3, 2, 0, 3, 1, 3, 3, 4, 1, 0, 4, 1, 0, 4, 0, 0, 3, 4, 4, 4, 2, 2, 1],
  [3, 1, 1, 0, 4, 3, 0, 4, 4, 4, 4, 3, 0, 3, 3, 3, 3, 4, 3, 2, 4, 3, 1, 3, 3, 4, 4, 3, 0, 4],
  [4, 2, 2, 2, 0, 1, 0, 3, 3, 3, 0, 0, 3, 4, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 4, 1, 2, 2, 3],
  [2, 1, 4, 3, 4, 3, 2, 4, 0, 3, 3, 0, 3, 2, 4, 0, 4, 4, 4, 3, 0, 3, 2, 4, 1, 2, 2, 0, 2, 1],
  [1, 1, 2, 2, 0, 1, 0, 3, 0, 1, 0, 0, 3, 1, 4, 0, 2, 0, 2, 3, 3, 2, 4, 0, 3, 3, 3, 0, 0, 1],
  [0, 4, 2, 1, 4, 1, 0, 3, 2, 2, 4, 3, 1, 1, 2, 0, 4, 4, 0, 1, 2, 3, 3, 3, 1, 3, 2, 1, 0, 3],
  [1, 1, 3, 1, 3, 1, 4, 3, 1, 1, 1, 1, 4, 3, 3, 4, 0, 0, 3, 2, 0, 0, 4, 0, 1, 0, 4, 2, 0, 2],
  [4, 0, 2, 2, 0, 4, 1, 2, 4, 1, 2, 0, 1, 2, 4, 1, 4, 3, 1, 4, 0, 1, 4, 1, 2, 0, 1, 3, 0, 2],
  [1, 1, 4, 2, 3, 4, 4, 2, 0, 0, 1, 1, 4, 0, 1, 2, 1, 0, 3, 4, 1, 1, 0, 0, 2, 1, 0, 2, 3, 1],
  [2, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 0, 1, 1, 4, 0, 0, 3, 2, 2, 0, 3, 4, 2, 4],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 3, 0, 2, 0, 2, 0, 3, 2, 1, 4, 0, 1, 4, 0, 3, 3, 1, 3, 1, 0, 3, 1, 4, 1, 3, 1, 0, 1],
  [3, 3, 3, 4, 1, 2, 1, 1, 0, 4, 3, 2, 4, 1, 0, 1, 1, 4, 3, 2, 4, 1, 1, 3, 3, 3, 0, 1, 3, 4],
  [2, 2, 1, 2, 1, 2, 3, 2, 2, 2, 2, 1, 3, 1, 1, 3, 0, 1, 1, 4, 0, 0, 3, 2, 2, 0, 3, 4, 2, 4],
  [1, 4, 2, 1, 4, 1, 0, 3, 2, 2, 4, 3, 2, 1, 0, 3, 4, 4, 4, 1, 3, 3, 3, 3, 0, 3, 3, 3, 0, 4],
  [0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 4, 1, 3, 0, 1, 4, 0, 2, 1, 1, 4, 0, 2, 4, 1, 3, 2, 0, 2, 0],
  [0, 3, 4, 2, 3, 2, 0, 1, 4, 4, 3, 1, 2, 2, 0, 0, 3, 3, 0, 2, 1, 1, 1, 1, 2, 1, 1, 2, 0, 4]
]


private def M2Cols : List (List Nat) := [
  [2, 0, 1, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 1, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 4, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 4, 0, 0, 0, 1, 3, 2, 0, 0, 1],
  [2, 4, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 4, 3, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 1, 0],
  [4, 0, 3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 4, 0, 3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 4, 3, 3, 1, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 3, 3, 1, 4, 0, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 0, 4, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 4, 0, 1, 0, 0, 1, 3, 2, 2]
]


private def M1Fn : Nat → Nat → Int := matEntry dF1Terms rows1Mon 1
private def M2Fn : Nat → Nat → Int := matEntry dF2Terms rows2Mon 0

private lemma L1_lens : checkRowLens 29 L1Rows 0 = true := rfl
private lemma M1_match : checkMatchMat 29 M1Fn M1Cols 0 = true := rfl
private lemma M1_prod : checkMat M1Cols L1Rows 0 = true := rfl

private lemma L2_lens : checkRowLens 30 L2Rows 0 = true := rfl
private lemma M2_match : checkMatchMat 30 M2Fn M2Cols 0 = true := rfl
private lemma M2_prod : checkMat M2Cols L2Rows 0 = true := rfl

-- Section 7: finrank ker (relationMap arrangementTwo 3) = 0

private lemma ker_two_eq_bot : (relationMap arrangementTwo 3).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  let v : Fin 30 → ℂ := fun col =>
    coeff (mon3 ⟨col.val % 10, Nat.mod_lt _ (by omega)⟩)
      (g ⟨col.val / 10, by omega⟩ : PlanePolynomial)
  let M2 : Matrix (Fin 30) (Fin 30) ℂ := Matrix.of fun i j => (M2Fn i.val j.val : ℂ)
  have hv : M2.mulVec v = 0 := by
    ext r
    simp only [M2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hcoeff := congrArg (coeff (mkMon (rows2Mon r.val).1 (rows2Mon r.val).2.1 (rows2Mon r.val).2.2)) hg
    rw [coeff_zero, relationMap_coeff_eq_sum arrangementTwo dF2Terms pderiv_prod_A2] at hcoeff
    convert hcoeff using 1
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [M2Fn, matEntry, Nat.add_zero, v]
    split_ifs <;> simp
  have hdet : M2.det ≠ 0 :=
    matrix_det_ne_zero_of_mod5 M2Fn L2Rows M2Cols L2_lens M2_match M2_prod
  have hv0 : v = 0 := mulVec_eq_zero_of_det_ne_zero M2 hdet v hv
  funext k
  apply Subtype.ext
  change (g k : PlanePolynomial) = 0
  rw [homogeneous_deg3_eq_sum (g k : PlanePolynomial) (g k).property]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hcol := congrFun hv0 ⟨10 * k.val + m.val, by omega⟩
  simp only [v, Pi.zero_apply] at hcol
  have hm : (⟨(10 * k.val + m.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = m :=
    Fin.ext (by dsimp; omega)
  have hk : (⟨(10 * k.val + m.val) / 10, by omega⟩ : Fin 3) = k :=
    Fin.ext (by dsimp; omega)
  rw [hm, hk] at hcol
  simp [hcol]

private lemma finrank_ker_two : Module.finrank ℂ (relationMap arrangementTwo 3).ker = 0 := by
  rw [ker_two_eq_bot]
  exact finrank_bot ℂ _

-- Section 8: finrank ker (relationMap arrangementOne 3) = 1

private def g0Terms_0 : List (Nat × Nat × Nat × Int) :=
  [(0, 0, 3, -36), (0, 1, 2, 24), (0, 2, 1, 36), (0, 3, 0, -12), (2, 0, 1, 13), (2, 1, 0, -7)]

private def g0Terms_1 : List (Nat × Nat × Nat × Int) :=
  [(1, 0, 2, -12), (1, 1, 1, 13), (1, 2, 0, 11), (3, 0, 0, 6)]

private def g0Terms_2 : List (Nat × Nat × Nat × Int) :=
  [(1, 0, 2, -17), (1, 1, 1, 5), (1, 2, 0, 24), (3, 0, 0, 6)]

private noncomputable def g0 : Coordinates → homogeneousSubmodule Coordinates ℂ 3
  | ⟨0, _⟩ => ⟨polyOfTerms g0Terms_0, (mem_homogeneousSubmodule 3 _).mpr
      (isHomogeneous_polyOfTerms 3 g0Terms_0 (by decide))⟩
  | ⟨1, _⟩ => ⟨polyOfTerms g0Terms_1, (mem_homogeneousSubmodule 3 _).mpr
      (isHomogeneous_polyOfTerms 3 g0Terms_1 (by decide))⟩
  | ⟨2, _⟩ => ⟨polyOfTerms g0Terms_2, (mem_homogeneousSubmodule 3 _).mpr
      (isHomogeneous_polyOfTerms 3 g0Terms_2 (by decide))⟩

private lemma g0_mem_ker : g0 ∈ (relationMap arrangementOne 3).ker := by
  rw [LinearMap.mem_ker]
  simp only [relationMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
  rw [pderiv_prod_A1 0, pderiv_prod_A1 1, pderiv_prod_A1 2]
  simp [g0, g0Terms_0, g0Terms_1, g0Terms_2, dF1Terms, dF1Terms_0, dF1Terms_1, dF1Terms_2,
    polyOfTerms, monomial_mkMon]
  ring

private lemma g0_coeff_0 : coeff (mon3 0) (g0 0 : PlanePolynomial) = -36 := by
  change coeff (mkMon 0 0 3) (polyOfTerms g0Terms_0) = -36
  rw [coeff_polyOfTerms]
  simp [g0Terms_0, coeffOfTerms, mkMon_apply_0, mkMon_apply_1, mkMon_apply_2]

private lemma g0_ne_zero : g0 ≠ 0 := by
  intro h
  have hc := congrArg (fun f => coeff (mon3 0) (f 0 : PlanePolynomial)) h
  rw [g0_coeff_0] at hc
  simp at hc

private lemma ker_one_eq_span :
    (relationMap arrangementOne 3).ker = Submodule.span ℂ {g0} := by
  apply le_antisymm
  · intro g hg
    let t : ℂ := coeff (mon3 0) (g 0 : PlanePolynomial) / (-36 : ℂ)
    let h : Coordinates → homogeneousSubmodule Coordinates ℂ 3 := g - t • g0
    have hh_ker : h ∈ (relationMap arrangementOne 3).ker :=
      Submodule.sub_mem _ hg (Submodule.smul_mem _ t g0_mem_ker)
    have hh0 : coeff (mon3 0) (h 0 : PlanePolynomial) = 0 := by
      change coeff (mon3 0) ((g 0 : PlanePolynomial) - t • (g0 0 : PlanePolynomial)) = 0
      rw [coeff_sub, coeff_smul, smul_eq_mul, g0_coeff_0]
      dsimp [t]
      ring
    rw [LinearMap.mem_ker] at hh_ker
    let v : Fin 29 → ℂ := fun c =>
      coeff (mon3 ⟨(c.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
        (h ⟨(c.val + 1) / 10, by omega⟩ : PlanePolynomial)
    let M1 : Matrix (Fin 29) (Fin 29) ℂ := Matrix.of fun i j => (M1Fn i.val j.val : ℂ)
    have hv : M1.mulVec v = 0 := by
      ext r
      simp only [M1, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hcoeff := congrArg (coeff (mkMon (rows1Mon r.val).1 (rows1Mon r.val).2.1 (rows1Mon r.val).2.2)) hh_ker
      rw [coeff_zero, relationMap_coeff_eq_sum arrangementOne dF1Terms pderiv_prod_A1] at hcoeff
      rw [Fin.sum_univ_succ] at hcoeff
      have hfirst : coeff (mon3 ⟨(0 : Fin 30).val % 10, Nat.mod_lt _ (by omega)⟩)
          (h ⟨(0 : Fin 30).val / 10, by omega⟩ : PlanePolynomial) = 0 := hh0
      rw [hfirst, mul_zero, zero_add] at hcoeff
      convert hcoeff using 1
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [M1Fn, matEntry, Fin.val_succ, v]
      split_ifs <;> simp
    have hdet : M1.det ≠ 0 :=
      matrix_det_ne_zero_of_mod5 M1Fn L1Rows M1Cols L1_lens M1_match M1_prod
    have hv0 : v = 0 := mulVec_eq_zero_of_det_ne_zero M1 hdet v hv
    have hh_zero : h = 0 := by
      funext k
      apply Subtype.ext
      change (h k : PlanePolynomial) = 0
      rw [homogeneous_deg3_eq_sum (h k : PlanePolynomial) (h k).property]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hkm : 10 * k.val + m.val = 0
      · have hk0 : k = 0 := Fin.ext (by omega)
        have hm0 : m = 0 := Fin.ext (by omega)
        subst hk0; subst hm0
        simp [hh0]
      · have hcol := congrFun hv0 ⟨10 * k.val + m.val - 1, by omega⟩
        simp only [v, Pi.zero_apply] at hcol
        have hm : (⟨((10 * k.val + m.val - 1) + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = m :=
          Fin.ext (by dsimp; omega)
        have hk : (⟨((10 * k.val + m.val - 1) + 1) / 10, by omega⟩ : Fin 3) = k :=
          Fin.ext (by dsimp; omega)
        rw [hm, hk] at hcol
        simp [hcol]
    have hg_eq : g = t • g0 := sub_eq_zero.mp hh_zero
    rw [hg_eq]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton g0))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact g0_mem_ker

private lemma finrank_ker_one : Module.finrank ℂ (relationMap arrangementOne 3).ker = 1 := by
  rw [ker_one_eq_span]
  exact finrank_span_singleton g0_ne_zero

end OMA.Solution_arxiv_2606_31452

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31452.main :=
  ⟨OMA.Solution_arxiv_2606_31452.smooth_and_transverse_one,
   OMA.Solution_arxiv_2606_31452.smooth_and_transverse_two,
   OMA.Solution_arxiv_2606_31452.combinatorial_equiv,
   OMA.Solution_arxiv_2606_31452.finrank_ker_one,
   OMA.Solution_arxiv_2606_31452.finrank_ker_two⟩
