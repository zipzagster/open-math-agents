import OMAStatements.S_oeis_a238373

open OMA.S_oeis_a238373

private def foldResidue (m a : ℤ) : ℤ := min (a % m) ((-a) % m)

private theorem fold_congr {m a b : ℤ} (h : a ≡ b [ZMOD m]) :
    foldResidue m a = foldResidue m b := by
  unfold foldResidue
  rw [show a % m = b % m from h, show -a % m = -b % m from h.neg]

private theorem fold_neg (m a : ℤ) : foldResidue m (-a) = foldResidue m a := by
  simp [foldResidue, min_comm]

private theorem fold_mod (m a : ℤ) :
    foldResidue m a ≡ a [ZMOD m] ∨ foldResidue m a ≡ -a [ZMOD m] := by
  unfold foldResidue
  rcases le_total (a % m) ((-a) % m) with h | h
  · left
    rw [min_eq_left h]
    exact Int.mod_modEq _ _
  · right
    rw [min_eq_right h]
    exact Int.mod_modEq _ _

private theorem fold_on_interval {m a : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (hal : a < m) :
    foldResidue m a = min a (m - a) := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp [foldResidue, min_eq_left hm.le]
  · unfold foldResidue
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt ha.le hal,
      Int.emod_eq_of_lt (by omega : 0 ≤ m - a) (by omega : m - a < m)]

private theorem fold_range {n : ℕ} (hn : 3 ≤ n) (a : ℤ) :
    0 ≤ foldResidue (2 * (n : ℤ) - 1) a ∧ foldResidue (2 * (n : ℤ) - 1) a < n := by
  let m : ℤ := 2 * (n : ℤ) - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hp : 0 ≤ a % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hl : a % m < m := Int.emod_lt_of_pos _ hm
  have he : foldResidue m a = foldResidue m (a % m) :=
    fold_congr (Int.mod_modEq a m).symm
  change 0 ≤ foldResidue m a ∧ foldResidue m a < n
  rw [he, fold_on_interval hm hp hl]
  simp only [le_min_iff, min_lt_iff]
  dsimp [m] at *
  omega

private theorem iterate_fold {n : ℕ} (hn : 3 ≤ n) {i : ℤ} (hi : 0 ≤ i) (hin : i < n)
    (k : ℕ) : (shuffle n)^[k] i = foldResidue (2 * (n : ℤ) - 1) ((2 : ℤ)^k * i) := by
  let m : ℤ := 2 * (n : ℤ) - 1
  have hm : 0 < m := by dsimp [m]; omega
  change _ = foldResidue m _
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    rw [fold_on_interval hm hi (by dsimp [m]; omega), min_eq_left (by dsimp [m]; omega)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    let a : ℤ := (2 : ℤ)^k * i
    obtain ⟨hf, hfl⟩ := fold_range hn a
    change min (2 * foldResidue m a) (m - 2 * foldResidue m a) =
      foldResidue m ((2 : ℤ)^(k + 1) * i)
    change 0 ≤ foldResidue m a at hf
    change foldResidue m a < n at hfl
    have hmn : m = 2 * (n : ℤ) - 1 := rfl
    have hfmod : 2 * foldResidue m a < m := by omega
    rw [← fold_on_interval hm (by omega) hfmod,
      show (2 : ℤ)^(k + 1) * i = 2 * a by dsimp [a]; rw [pow_succ]; ring]
    rcases fold_mod m a with h | h
    · exact fold_congr (h.mul_left 2)
    · rw [fold_congr (h.mul_left 2), mul_neg, fold_neg]

theorem OMA.solution : type_of% @OMA.S_oeis_a238373.main := by
  intro n hn
  have hm : 2 * ((n - 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) - 1 := by omega
  unfold shuffleOrder suborder
  rw [hm]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 (by omega) (by omega)
    rw [iterate_fold hn (by omega) (by omega), mul_one] at h1
    rcases fold_mod (2 * (n : ℤ) - 1) ((2 : ℤ)^k) with hl | hr
    · rw [h1] at hl
      exact Or.inl hl.symm
    · rw [h1] at hr
      simpa using Or.inr hr.neg.symm
  · intro h i hi hin
    rw [iterate_fold hn hi hin]
    have hfold : foldResidue (2 * (n : ℤ) - 1) i = i := by
      rw [fold_on_interval (by omega) hi (by omega), min_eq_left (by omega)]
    rcases h with hl | hr
    · rw [fold_congr (hl.mul_right i), one_mul, hfold]
    · rw [fold_congr (hr.mul_right i), neg_one_mul, fold_neg, hfold]
