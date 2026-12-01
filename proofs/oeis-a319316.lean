import OMAStatements.S_oeis_a319316

open OMA.S_oeis_a319316 (fours threes proportion)

private lemma fours_eq (n : ℕ) : fours n = (n - (Nat.digits 2 n).sum) / 2 := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ n
  norm_num at h
  unfold fours
  rw [Nat.factorization_def n.factorial Nat.prime_two, h]

private lemma two_mul_threes_eq (n : ℕ) : 2 * threes n = n - (Nat.digits 3 n).sum := by
  have h := @sub_one_mul_padicValNat_factorial 3 ⟨Nat.prime_three⟩ n
  norm_num at h
  unfold threes
  rw [Nat.factorization_def n.factorial Nat.prime_three, h]

private lemma threes_lt_fours_iff (n : ℕ) :
    threes n < fours n ↔ (Nat.digits 2 n).sum + 2 ≤ (Nat.digits 3 n).sum := by
  have h2 := fours_eq n
  have h3 := two_mul_threes_eq n
  have hs2 : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  have hs3 : (Nat.digits 3 n).sum ≤ n := Nat.digit_sum_le 3 n
  omega

private lemma digits_sum_mul_add {b q r : ℕ} (hb : 1 < b) (hr : r < b) :
    (Nat.digits b (q * b + r)).sum = (Nat.digits b q).sum + r := by
  by_cases hrq : r = 0 ∧ q = 0
  · rcases hrq with ⟨rfl, rfl⟩
    simp
  · have hne : r ≠ 0 ∨ q ≠ 0 := by
      by_contra h
      push Not at h
      exact hrq h
    rw [show q * b + r = r + b * q by ring, Nat.digits_add b hb r q hr hne, List.sum_cons, add_comm]

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (b M : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.range (M * b), f n =
      ∑ q ∈ Finset.range M, ∑ r ∈ Finset.range b, f (q * b + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_sq_two (k : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k), (2 * ((Nat.digits 2 n).sum : ℝ) - k) ^ 2 =
      (k : ℝ) * (2 ^ k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, sum_range_mul 2 (2 ^ k)]
    have hstep : ∀ q : ℕ,
        ∑ r ∈ Finset.range 2, (2 * ((Nat.digits 2 (q * 2 + r)).sum : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 =
          2 * (2 * ((Nat.digits 2 q).sum : ℝ) - k) ^ 2 + 2 := by
      intro q
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [digits_sum_mul_add one_lt_two (by decide : 0 < 2),
        digits_sum_mul_add one_lt_two (by decide : 1 < 2)]
      push_cast
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma sum_sq_three (m : ℕ) :
    ∑ n ∈ Finset.range (3 ^ m), (((Nat.digits 3 n).sum : ℝ) - m) ^ 2 =
      (2 / 3 : ℝ) * (m : ℝ) * (3 ^ m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, sum_range_mul 3 (3 ^ m)]
    have hstep : ∀ q : ℕ,
        ∑ r ∈ Finset.range 3, (((Nat.digits 3 (q * 3 + r)).sum : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 =
          3 * (((Nat.digits 3 q).sum : ℝ) - m) ^ 2 + 2 := by
      intro q
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [digits_sum_mul_add (by decide : 1 < 3) (by decide : 0 < 3),
        digits_sum_mul_add (by decide : 1 < 3) (by decide : 1 < 3),
        digits_sum_mul_add (by decide : 1 < 3) (by decide : 2 < 3)]
      push_cast
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma card_filter_le_div {N M : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {c S : ℝ} (hNM : N ≤ M) (hc : 0 < c)
    (hf_nonneg : ∀ n ∈ Finset.range M, 0 ≤ f n)
    (hf_lower : ∀ n ∈ (Finset.range N).filter P, c ≤ f n)
    (hf_sum : ∑ n ∈ Finset.range M, f n ≤ S) :
    (((Finset.range N).filter P).card : ℝ) ≤ S / c := by
  have hsub : (Finset.range N).filter P ⊆ Finset.range M :=
    (Finset.filter_subset _ _).trans (Finset.range_mono hNM)
  have h1 : (((Finset.range N).filter P).card : ℝ) * c ≤
      ∑ n ∈ (Finset.range N).filter P, f n := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hf_lower
  have h2 : ∑ n ∈ (Finset.range N).filter P, f n ≤ ∑ n ∈ Finset.range M, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hf_nonneg n hn
  exact (le_div_iff₀ hc).mpr (h1.trans (h2.trans hf_sum))

private lemma proportion_not_lt_le {N : ℕ} (hN : 2 ^ 100 ≤ N) :
    proportion (fun n => ¬ (threes n < fours n)) N ≤ 2000 / (Nat.log 2 N : ℝ) := by
  have hN0 : N ≠ 0 := by
    have : 0 < 2 ^ 100 := by positivity
    omega
  set k := Nat.log 2 N
  set m := Nat.log 3 N
  have hk100 : 100 ≤ k := Nat.le_log_of_pow_le one_lt_two hN
  have hk2_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN0
  have hN_lt2 : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hm3_le : 3 ^ m ≤ N := Nat.pow_log_le_self 3 hN0
  have hN_lt3 : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) N
  have h5k : 5 * k < 8 * (m + 1) := by
    have hpow : 2 ^ (5 * k) < 2 ^ (8 * (m + 1)) := by
      calc 2 ^ (5 * k)
          = (2 ^ k) ^ 5 := by rw [← pow_mul, mul_comm]
        _ ≤ N ^ 5 := Nat.pow_le_pow_left hk2_le 5
        _ < (3 ^ (m + 1)) ^ 5 := Nat.pow_lt_pow_left hN_lt3 (by decide)
        _ = (3 ^ 5) ^ (m + 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ 8) ^ (m + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (8 * (m + 1)) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow
  have hmk : m ≤ k := by
    have hlt : 3 ^ m < 3 ^ (k + 1) := by
      calc 3 ^ m ≤ N := hm3_le
        _ < 2 ^ (k + 1) := hN_lt2
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
    have hm_lt : m < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
    omega
  let P1 : ℕ → Prop := fun n => (k : ℝ) / 10 ≤ 2 * ((Nat.digits 2 n).sum : ℝ) - ((k : ℝ) + 1)
  let P2 : ℕ → Prop := fun n => ((Nat.digits 3 n).sum : ℝ) ≤ ((m : ℝ) + 1) - (k : ℝ) / 20
  classical
  have hbad_sub : (Finset.range N).filter (fun n => ¬ (threes n < fours n)) ⊆
      (Finset.range N).filter P1 ∪ (Finset.range N).filter P2 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases hn with ⟨hnN, hnot⟩
    rw [threes_lt_fours_iff] at hnot
    by_contra hneither
    push Not at hneither
    have hb1 : 2 * ((Nat.digits 2 n).sum : ℝ) - ((k : ℝ) + 1) < (k : ℝ) / 10 := by
      have : ¬ P1 n := hneither.1 hnN
      dsimp [P1] at this
      linarith
    have hb2 : ((m : ℝ) + 1) - (k : ℝ) / 20 < ((Nat.digits 3 n).sum : ℝ) := by
      have : ¬ P2 n := hneither.2 hnN
      dsimp [P2] at this
      linarith
    have h5kr : (5 : ℝ) * (k : ℝ) < 8 * ((m : ℝ) + 1) := by exact_mod_cast h5k
    have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
    have hle_real : ((Nat.digits 2 n).sum : ℝ) + 2 ≤ ((Nat.digits 3 n).sum : ℝ) := by linarith
    have hle_nat : (Nat.digits 2 n).sum + 2 ≤ (Nat.digits 3 n).sum := by exact_mod_cast hle_real
    exact hnot hle_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hS1 : (((Finset.range N).filter P1).card : ℝ) ≤
      200 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by
    have h := card_filter_le_div (N := N) (M := 2 ^ (k + 1)) (P := P1)
      (f := fun n => (2 * ((Nat.digits 2 n).sum : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2)
      (c := (k : ℝ) ^ 2 / 100) (S := ((k + 1 : ℕ) : ℝ) * (2 ^ (k + 1) : ℝ))
      hN_lt2.le (by positivity)
      (fun n _ => sq_nonneg _)
      (fun n hn => by
        have hP : (k : ℝ) / 10 ≤ 2 * ((Nat.digits 2 n).sum : ℝ) - ((k : ℝ) + 1) :=
          (Finset.mem_filter.mp hn).2
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith)
      (by rw [sum_sq_two])
    have h2N : (2 ^ (k + 1) : ℝ) ≤ 2 * (N : ℝ) := by
      have : 2 ^ (k + 1) ≤ 2 * N := by rw [Nat.pow_succ]; omega
      exact_mod_cast this
    have hk1_r : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    calc (((Finset.range N).filter P1).card : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) * (2 ^ (k + 1) : ℝ) / ((k : ℝ) ^ 2 / 100) := h
      _ ≤ ((k : ℝ) + 1) * (2 * (N : ℝ)) / ((k : ℝ) ^ 2 / 100) := by gcongr
      _ = 200 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by ring
  have hS2 : (((Finset.range N).filter P2).card : ℝ) ≤
      800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by
    have h := card_filter_le_div (N := N) (M := 3 ^ (m + 1)) (P := P2)
      (f := fun n => (((Nat.digits 3 n).sum : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2)
      (c := (k : ℝ) ^ 2 / 400) (S := (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) * (3 ^ (m + 1) : ℝ))
      hN_lt3.le (by positivity)
      (fun n _ => sq_nonneg _)
      (fun n hn => by
        have hP : ((Nat.digits 3 n).sum : ℝ) ≤ ((m : ℝ) + 1) - (k : ℝ) / 20 :=
          (Finset.mem_filter.mp hn).2
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith)
      (by rw [sum_sq_three])
    have h3N : (3 ^ (m + 1) : ℝ) ≤ 3 * (N : ℝ) := by
      have : 3 ^ (m + 1) ≤ 3 * N := by rw [Nat.pow_succ]; omega
      exact_mod_cast this
    have hmk_r : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
    calc (((Finset.range N).filter P2).card : ℝ)
        ≤ (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) * (3 ^ (m + 1) : ℝ) / ((k : ℝ) ^ 2 / 400) := h
      _ ≤ (2 / 3 : ℝ) * ((k : ℝ) + 1) * (3 * (N : ℝ)) / ((k : ℝ) ^ 2 / 400) := by gcongr
      _ = 800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by ring
  have hcard_tot : (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) ≤
      1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by
    have h1 : ((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card ≤
        ((Finset.range N).filter P1).card + ((Finset.range N).filter P2).card :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    have h1r : (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) ≤
        (((Finset.range N).filter P1).card : ℝ) + (((Finset.range N).filter P2).card : ℝ) := by
      exact_mod_cast h1
    calc (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ)
        ≤ (((Finset.range N).filter P1).card : ℝ) + (((Finset.range N).filter P2).card : ℝ) := h1r
      _ ≤ 200 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) +
            800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := add_le_add hS1 hS2
      _ = 1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ) := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hprop : proportion (fun n => ¬ (threes n < fours n)) N =
      (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) / (N : ℝ) := by
    unfold proportion
    congr 2
  rw [hprop]
  have hdiv : (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) / (N : ℝ) ≤
      1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
    calc (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) / (N : ℝ)
        ≤ (1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcard_tot hN_pos.le
      _ = 1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := mul_div_cancel_right₀ _ hN_pos.ne'
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    linarith
  have hstep1 : 1000 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ 1000 * (2 * (k : ℝ)) / (k : ℝ) ^ 2 := by
    gcongr
  have hstep2 : 1000 * (2 * (k : ℝ)) / (k : ℝ) ^ 2 = 2000 / (k : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
    norm_num
  exact hdiv.trans (hstep1.trans_eq hstep2)

private lemma proportion_nonneg (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    0 ≤ proportion P N := by
  unfold proportion
  positivity

private lemma tendsto_not_lt :
    Filter.Tendsto (proportion (fun n => ¬ (threes n < fours n))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2000 / ε)
  refine ⟨2 ^ max K0 100, fun N hN => ?_⟩
  have hN100 : 2 ^ 100 ≤ N := (Nat.pow_le_pow_right (by decide) (le_max_right K0 100)).trans hN
  have hk_ge : max K0 100 ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two hN
  have hk_K0 : (K0 : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast (le_max_left K0 100).trans hk_ge
  have hk_pos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by
    have : 0 < Nat.log 2 N := by omega
    exact_mod_cast this
  have hle : proportion (fun n => ¬ (threes n < fours n)) N ≤ 2000 / (Nat.log 2 N : ℝ) :=
    proportion_not_lt_le hN100
  have hlt : 2000 / (Nat.log 2 N : ℝ) < ε := by
    have hK0_pos : 0 < (K0 : ℝ) := lt_trans (by positivity) hK0
    calc 2000 / (Nat.log 2 N : ℝ)
        ≤ 2000 / (K0 : ℝ) := by gcongr
      _ < ε := (div_lt_iff₀ hK0_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hK0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (proportion_nonneg _ N)]
  exact lt_of_le_of_lt hle hlt

theorem OMA.solution : type_of% @OMA.S_oeis_a319316.main := by
  have h_not := tendsto_not_lt
  have h1 : Filter.Tendsto (proportion (fun n => threes n < fours n)) Filter.atTop (nhds 1) := by
    have hev : (fun N => 1 - proportion (fun n => ¬ (threes n < fours n)) N) =ᶠ[Filter.atTop]
        proportion (fun n => threes n < fours n) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hsum : ((Finset.range N).filter (fun n => threes n < fours n)).card +
          ((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card = N := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
      have hsum_r : (((Finset.range N).filter (fun n => threes n < fours n)).card : ℝ) +
          (((Finset.range N).filter (fun n => ¬ (threes n < fours n))).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum
      unfold proportion
      rw [sub_eq_iff_eq_add, add_comm, ← add_div, add_comm, hsum_r, div_self hN0]
    refine Filter.Tendsto.congr' hev ?_
    simpa using tendsto_const_nhds.sub h_not
  have h2 : Filter.Tendsto (proportion (fun n => fours n < threes n)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_not
      (fun N => proportion_nonneg _ N) (fun N => ?_)
    unfold proportion
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
      (Nat.cast_nonneg N)
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, by omega⟩
  have h3 : Filter.Tendsto (proportion (fun n => fours n = threes n)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_not
      (fun N => proportion_nonneg _ N) (fun N => ?_)
    unfold proportion
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
      (Nat.cast_nonneg N)
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, by omega⟩
  exact ⟨h1, h2, h3⟩
