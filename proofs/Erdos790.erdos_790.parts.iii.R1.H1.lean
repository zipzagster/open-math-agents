import OMAReductions.R_Erdos790_erdos_790_parts_iii_R1

open Filter

theorem OMA.solution : OMA.R_Erdos790_erdos_790_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos790_erdos_790_parts_iii_R1.H1
  rintro ⟨m, N₀, hm, hH⟩
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hN0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  classical
  have hG0 : Erdos790.Guarantees n 0 := by
    intro A _
    refine ⟨∅, Finset.empty_subset _, ?_, le_refl _⟩
    intro a ha
    simp at ha
  have hG : Erdos790.Guarantees n (Erdos790.l n) := by
    unfold Erdos790.l
    exact Nat.findGreatest_spec (Nat.zero_le n) hG0
  obtain ⟨A, hA, hAB⟩ := hH n hN0
  obtain ⟨B, hBA, hBfree, hlB⟩ := hG A hA
  have hlt : B.card ^ m < n ^ (m - 1) := hAB B hBA hBfree
  have hlm : (Erdos790.l n) ^ m < n ^ (m - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hlB m) hlt
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlR : ((Erdos790.l n : ℝ)) ^ (m : ℝ) < (n : ℝ) ^ ((m : ℝ) - 1) := by
    have : ((Erdos790.l n : ℝ)) ^ m < (n : ℝ) ^ (m - 1) := by exact_mod_cast hlm
    rw [Real.rpow_natCast]
    have hm1 : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hm1, Real.rpow_natCast]
    exact this
  have h0 : (0 : ℝ) ≤ (Erdos790.l n : ℝ) := Nat.cast_nonneg _
  have key := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) hlR (show (0 : ℝ) < 1 / (m : ℝ) by positivity)
  rw [← Real.rpow_mul h0, ← Real.rpow_mul hnpos.le] at key
  have e1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
  have e2 : ((m : ℝ) - 1) * (1 / (m : ℝ)) = 1 - 1 / (m : ℝ) := by field_simp
  rw [e1, e2, Real.rpow_one] at key
  exact key
