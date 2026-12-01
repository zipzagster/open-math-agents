import OMAStatements.S_mo_404759
import Mathlib

open OMA.S_mo_404759

open MeasureTheory ProbabilityTheory Filter

theorem mo404759_key {Ω : Type} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m0) (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) (α ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) :
    μ.real {x | ε ≤ ‖Z x - α‖} ≤ μ.real {x | ε / 2 ≤ ‖μ[Z | m] x - α‖} +
      μ.real {x | η ≤ ‖condVar m Z μ x - 0‖} + 4 * η / ε ^ 2 := by
  set C := μ[Z | m]
  set V := condVar m Z μ
  set A := {x | V x < η}
  have hVm : StronglyMeasurable[m] V := stronglyMeasurable_condExp
  have hAm : MeasurableSet[m] A := measurableSet_lt hVm.measurable measurable_const
  have hA0 : @MeasurableSet Ω m0 A := hm _ hAm
  have hC2 : MemLp C 2 μ := hZ.condExp (by norm_num)
  have hW : Integrable (fun x => (Z x - C x) ^ 2) μ := (hZ.sub hC2).integrable_sq
  have hint : ∫ x in A, V x ∂μ = ∫ x in A, (Z x - C x) ^ 2 ∂μ := by
    have := setIntegral_condExp hm (f := (Z - μ[Z | m]) ^ 2) (μ := μ) hW hAm
    exact this
  have hVint : Integrable V μ := integrable_condExp
  have hle1 : ∫ x in A, V x ∂μ ≤ η := by
    have h1 : ∫ x in A, V x ∂μ ≤ ∫ x in A, η ∂μ :=
      setIntegral_mono_on hVint.integrableOn (integrableOn_const) hA0 (fun x hx => le_of_lt hx)
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : μ.real A ≤ 1 := measureReal_le_one
    nlinarith
  -- Markov on A
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict A)
    (Filter.Eventually.of_forall (fun x => sq_nonneg (Z x - C x))) hW.restrict (ε ^ 2 / 4)
  have hB : μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) ≤
      (μ.restrict A).real {x | ε ^ 2 / 4 ≤ (Z x - C x) ^ 2} := by
    have hsub : {x | ε / 2 ≤ ‖Z x - C x‖} ⊆ {x | ε ^ 2 / 4 ≤ (Z x - C x) ^ 2} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
      have : (ε / 2) ^ 2 ≤ |Z x - C x| ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
      rw [sq_abs] at this; linarith
    calc μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A)
        ≤ μ.real ({x | ε ^ 2 / 4 ≤ (Z x - C x) ^ 2} ∩ A) :=
          measureReal_mono (Set.inter_subset_inter_left _ hsub)
      _ ≤ (μ.restrict A).real {x | ε ^ 2 / 4 ≤ (Z x - C x) ^ 2} := by
          unfold Measure.real
          exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_restrict_apply _ _)
  have hmid : μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) ≤ 4 * η / ε ^ 2 := by
    have h3 : ε ^ 2 / 4 * μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) ≤ η := by
      have := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ ε ^ 2 / 4)
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcover : {x | ε ≤ ‖Z x - α‖} ⊆ {x | ε / 2 ≤ ‖C x - α‖} ∪
      {x | η ≤ ‖V x - 0‖} ∪ ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, A, Real.norm_eq_abs,
      sub_zero] at hx ⊢
    by_cases h1 : ε / 2 ≤ |C x - α|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : η ≤ |V x|
      · exact Or.inl (Or.inr h2)
      · right
        refine ⟨?_, lt_of_le_of_lt (le_abs_self _) (not_le.1 h2)⟩
        have := abs_sub_le (Z x) (C x) α
        have : |Z x - α| ≤ |Z x - C x| + |C x - α| := this
        rw [not_le] at h1
        linarith
  calc μ.real {x | ε ≤ ‖Z x - α‖}
      ≤ μ.real ({x | ε / 2 ≤ ‖C x - α‖} ∪ {x | η ≤ ‖V x - 0‖} ∪
          ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A)) := measureReal_mono hcover
    _ ≤ μ.real ({x | ε / 2 ≤ ‖C x - α‖} ∪ {x | η ≤ ‖V x - 0‖}) +
          μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) := measureReal_union_le _ _
    _ ≤ μ.real {x | ε / 2 ≤ ‖C x - α‖} + μ.real {x | η ≤ ‖V x - 0‖} +
          μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_404759.main := by
  intro Ω E F _ mE _ μ _ X Y f α hX hY hf _ hL2 hC hV
  rw [tendstoInMeasure_iff_measureReal_norm] at hC hV ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η := δ * ε ^ 2 / 16 with hηdef
  have hη : 0 < η := by positivity
  have h1 := Metric.tendsto_atTop.1 (hC (ε / 2) (by positivity)) (δ / 3) (by positivity)
  have h2 := Metric.tendsto_atTop.1 (hV η hη) (δ / 3) (by positivity)
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n (le_of_max_le_left hn)
  have a2 := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero] at a1 a2 ⊢
  have k := mo404759_key μ (MeasurableSpace.comap (X n) mE) (hX n).comap_le
    (fun ω => f (X n ω, Y n ω)) (hL2 n) α ε η hε hη
  have e1 : 0 ≤ μ.real {x | ε ≤ ‖f (X n x, Y n x) - α‖} := measureReal_nonneg
  rw [abs_of_nonneg e1]
  rw [abs_lt] at a1 a2
  have : 4 * η / ε ^ 2 = δ / 4 := by rw [hηdef]; field_simp; ring
  linarith [a1.2, a2.2]
