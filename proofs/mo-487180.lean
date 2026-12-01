import OMAStatements.S_mo_487180

open OMA.S_mo_487180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := by
  classical
  intro h
  let f₁ := floorSum [1, 1, 1, 2, 3]
  let f₂ := floorSum [1, 1, 2, 2, 2]
  let f₃ := floorSum [1, 1, 3, 3]
  let f₄ := floorSum [2, 2, 2, 2]
  let S : Finset (ℝ → ℤ) := {f₁, f₂, f₃, f₄}
  obtain ⟨x, _, f, hf, uniq⟩ := h S (by simp [S]) (by
    intro g hg
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, rfl⟩ <;> decide)
  have bounds (k : ℕ) (hk : 0 < k) :
      (k : ℤ) * ⌊x⌋ ≤ ⌊(k : ℝ) * x⌋ ∧ ⌊(k : ℝ) * x⌋ < (k : ℤ) * (⌊x⌋ + 1) := by
    rw [Int.le_floor, Int.floor_lt]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left (Int.floor_le x) (Nat.cast_nonneg k),
      mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) (by exact_mod_cast hk)⟩
  obtain ⟨a, b⟩ := bounds 2 (by decide)
  obtain ⟨c, d⟩ := bounds 3 (by decide)
  norm_num at a b c d
  have e : 3 * ⌊2 * x⌋ < 2 * (⌊3 * x⌋ + 1) := by
    suffices (↑(3 * ⌊2 * x⌋) : ℝ) < (↑(2 * (⌊3 * x⌋ + 1)) : ℝ) by exact_mod_cast this
    push_cast
    linarith [Int.floor_le (2 * x), Int.lt_floor_add_one (3 * x)]
  have tie {g k : ℝ → ℤ} (hg : g ∈ S) (hk : k ∈ S) (hne : g ≠ k)
      (he : g x = k x) (hle : g x ≤ f x) : False := by
    by_cases hh : g = f
    · subst f
      exact (ne_of_lt (uniq k hk hne.symm)) he
    · exact (not_lt_of_ge hle) (uniq g hg hh)
  have distinct {g k : ℝ → ℤ} (t : ℝ) (hn : g t ≠ k t) : g ≠ k :=
    fun hh => hn (congrFun hh t)
  have half : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have third : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have twoThirds : ⌊(2 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have twiceThird : ⌊2 * (1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  by_cases hb : ⌊2 * x⌋ = 2 * ⌊x⌋
  · refine tie (g := f₂) (k := f₄) (by simp [S]) (by simp [S]) (distinct (1 / 2) ?_) ?_ ?_
    · norm_num [f₂, f₄, floorSum, half]
    · norm_num [f₂, f₄, floorSum] <;> omega
    · rcases hf with rfl | rfl | rfl | rfl <;>
        norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega
  · by_cases hc : ⌊3 * x⌋ = 3 * ⌊x⌋ + 1
    · refine tie (g := f₁) (k := f₃) (by simp [S]) (by simp [S]) (distinct (1 / 3) ?_) ?_ ?_
      · norm_num [f₁, f₃, floorSum, third, twoThirds, twiceThird]
      · norm_num [f₁, f₃, floorSum] <;> omega
      · rcases hf with rfl | rfl | rfl | rfl <;>
          norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega
    · refine tie (g := f₁) (k := f₂) (by simp [S]) (by simp [S]) (distinct (1 / 3) ?_) ?_ ?_
      · norm_num [f₁, f₂, floorSum, third, twoThirds, twiceThird]
      · norm_num [f₁, f₂, floorSum] <;> omega
      · rcases hf with rfl | rfl | rfl | rfl <;>
          norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega
