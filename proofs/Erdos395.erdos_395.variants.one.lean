import FormalConjectures.ErdosProblems.«395»

/-! For the two orthogonal unit vectors of Carnielli and Carolino, the squared norm rules out every sign pattern. -/
theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.one := by
  rintro ⟨c, hc, h⟩
  let z : Fin 2 → ℂ := ![1, Complex.I]
  have hz : Erdos395.signedSumCount z 1 = 0 := by
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (by simp)
    intro e he
    have hs i : (e i : ℝ) ^ 2 = 1 := by
      rcases he.1 i with he | he <;> norm_num [he]
    have hb := pow_le_pow_left₀ (norm_nonneg _) he.2 2
    norm_num [z, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, ← sq, hs] at hb
  apply (half_pos hc).not_ge
  simpa [hz] using h 2 (by decide) z (by intro i; fin_cases i <;> simp [z])
