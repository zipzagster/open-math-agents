import OMAReductions.R_Erdos644_erdos_644_parts_i_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R1.H1 := by
  rintro ⟨hup, hlow⟩
  have hinf : ∀ p : ℕ → Prop, ∀ b₀, p b₀ → ∃ b, p b ∧ b ≤ b₀ ∧
      (⨅ (b : ℕ) (_ : p b), (b : ℕ∞)) = (b : ℕ∞) := by
    intro p b₀ h
    refine ⟨sInf {b | p b}, Nat.sInf_mem ⟨b₀, h⟩, Nat.sInf_le h, ?_⟩
    apply le_antisymm
    · exact iInf₂_le _ (Nat.sInf_mem ⟨b₀, h⟩)
    · exact le_iInf₂ fun b hb => by exact_mod_cast Nat.sInf_le hb
  have hbounds : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K,
      3 * m * k ≤ 4 * m * (Hypergraph.subfamilyTransversalBound k 7 2).toNat + 4 * k ∧
      4 * m * (Hypergraph.subfamilyTransversalBound k 7 2).toNat ≤ (3 * m + 4) * k := by
    intro m hm
    obtain ⟨K₁, h1⟩ := hup m hm
    obtain ⟨K₂, h2⟩ := hlow m hm
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
    have hb₀ : ∀ (V : Type) (F : Set (Finset V)), (∀ e ∈ F, e.card = k) →
        (∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
          (E : Set (Finset V)).HasFiniteTransversal 2) →
        F.HasFiniteTransversal ((3 * m + 4) * k / (4 * m)) := by
      intro V F hF hE
      obtain ⟨T, hT, hTF⟩ := h1 k hk1 V F hF hE
      refine ⟨T, ?_, hTF⟩
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
      exact hT
    obtain ⟨b, hbP, hble, hbeq⟩ := hinf (fun b => ∀ (V : Type) (F : Set (Finset V)),
        (∀ e ∈ F, e.card = k) →
        (∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
          (E : Set (Finset V)).HasFiniteTransversal 2) →
        F.HasFiniteTransversal b) _ hb₀
    have hφ : Hypergraph.subfamilyTransversalBound k 7 2 = (b : ℕ∞) := hbeq
    rw [hφ, ENat.toNat_coe]
    constructor
    · obtain ⟨V, F, hF, hE, hT⟩ := h2 k hk2
      obtain ⟨S, hS, hSF⟩ := hbP V F hF hE
      have h3 := hT S hSF
      have h4 := Nat.mul_le_mul_left (4 * m) hS
      linarith
    · have h4 := Nat.mul_le_mul_left (4 * m) hble
      have h5 := Nat.mul_div_le ((3 * m + 4) * k) (4 * m)
      linarith
  unfold Asymptotics.IsEquivalent
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / (3 * ε))
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have hεm : 4 < 3 * ε * m := by
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  obtain ⟨K, hK⟩ := hbounds m hm1
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hA, hB⟩ := hK k hk
  have hA' : (3:ℝ) * m * k ≤ 4 * m * ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) + 4 * k := by
    exact_mod_cast hA
  have hB' : (4:ℝ) * m * ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤ (3 * m + 4) * k := by
    exact_mod_cast hB
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hkε := mul_le_mul_of_nonneg_right hεm.le hk0
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 / 4 * k), abs_le]
  generalize ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) = r at hA' hB' ⊢
  constructor
  · have h1 : (m:ℝ) * (-(ε * (3 / 4 * k))) ≤ m * (r - 3 / 4 * k) := by linarith
    exact le_of_mul_le_mul_left h1 hm0
  · have h1 : (m:ℝ) * (r - 3 / 4 * k) ≤ m * (ε * (3 / 4 * k)) := by linarith
    exact le_of_mul_le_mul_left h1 hm0
