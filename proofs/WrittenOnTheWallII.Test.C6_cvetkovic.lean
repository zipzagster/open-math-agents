import FormalConjectures.WrittenOnTheWallII.Test

open Polynomial Matrix SimpleGraph WrittenOnTheWallII.Test

lemma OMA.L : (C6.adjMatrix ℝ).charpoly = (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
  rw [Matrix.charpoly, show charmatrix (C6.adjMatrix ℝ) =
      !![X, -1, 0, 0, 0, -1; -1, X, -1, 0, 0, 0; 0, -1, X, -1, 0, 0;
         0, 0, -1, X, -1, 0; 0, 0, 0, -1, X, -1; -1, 0, 0, 0, -1, X] by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply, cycleGraph_adj] <;> decide]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
  ring

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  unfold cvetkovic
  rw [OMA.L, roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
