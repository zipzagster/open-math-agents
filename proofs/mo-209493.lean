import OMAStatements.S_mo_209493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  intro S T
  have hS : S ^ 2 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hST : (S * T) ^ 3 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, T, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [S, Matrix.det_fin_two], by simp [T, Matrix.det_fin_two], by rw [hS, hST],
    by rw [hS]; simp, fun M => by rw [hS]; simp⟩
