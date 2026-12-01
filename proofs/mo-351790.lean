import OMAStatements.S_mo_351790

open Matrix
open scoped Kronecker

private def H : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i = 0 ∧ j = 0 then -1 else 1
private def e8 : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr rfl)
private def S : Matrix (Fin 8) (Fin 8) ℤ := reindex e8 e8 (H ⊗ₖ (H ⊗ₖ H))

theorem OMA.solution : type_of% @OMA.S_mo_351790.main := by
  have hSS : ∀ i j, (Sᵀ * S) i j = if i = j then 8 else 0 := by decide +kernel
  have hpm : ∀ i j, S i j = 1 ∨ S i j = -1 := fun i j => by
    simp only [S, reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact (by decide : ∀ a b d x y z : Fin 2, H a x * (H b y * H d z) = 1 ∨ H a x * (H b y * H d z) = -1) _ _ _ _ _ _
  have h7 : ∀ i, S i 7 = 1 ∧ S 7 i = 1 := fun i => by
    have he7 : e8.symm 7 = (1, 1, 1) := by decide
    simp only [S, reindex_apply, submatrix_apply, he7, kroneckerMap_apply]
    exact (by decide : ∀ a b d : Fin 2, H a 1 * (H b 1 * H d 1) = 1 ∧ H 1 a * (H 1 b * H 1 d) = 1) _ _ _
  have hdet : S.det = 4096 := by rw [S, det_reindex_self, det_kronecker, det_kronecker]; decide
  let c : ℝ := 1 / (2 * Real.sqrt 2)
  have hc : 0 < c := by positivity
  have hcsq : c ^ 2 * 8 = 1 := by rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le]; norm_num
  let f : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix
  refine ⟨c • f S, ?_, ?_, fun i j => ?_, fun i => ?_⟩
  · have hf : (f S)ᵀ * f S = (8 : ℝ) • 1 := by
      have h1 : f Sᵀ * f S = (8 : ℝ) • 1 := by
        rw [← map_mul]; ext i j
        have e := congrArg (Int.castRingHom ℝ) (hSS i j)
        by_cases hij : i = j <;> simpa [f, hij, Matrix.one_apply] using e
      exact h1
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, hf, smul_smul, smul_smul, show c * c * 8 = 1 by linear_combination hcsq, one_smul]
  · rw [det_smul, Fintype.card_fin, ← RingHom.map_det, hdet]
    simp only [eq_intCast, Int.cast_ofNat]; linear_combination (c ^ 6 * 512 + c ^ 4 * 64 + c ^ 2 * 8 + 1) * hcsq
  · have ha (a b : Fin 8) : |(c • f S) a b| = c := by
      rcases hpm a b with h | h <;> simp [f, h, abs_of_pos hc]
    rw [ha, ha]
  · simp [f, (h7 i).1, (h7 i).2, hc]
