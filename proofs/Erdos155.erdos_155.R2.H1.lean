import OMAReductions.R_Erdos155_erdos_155_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R2.H1 := by
  intro h k hk
  obtain ⟨N₀, hN₀⟩ := h k hk
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  unfold Erdos155.F Finset.maxSidonSubsetCard
  obtain ⟨A, hAmem, hAeq⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 (N + k)).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsSidon]⟩⟩ Finset.card
  rw [hAeq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hAmem
  obtain ⟨hAsub, hAS⟩ := hAmem
  have le_F : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) →
      B.card ≤ ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).sup
        Finset.card :=
    fun B hB hBS => Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hBS⟩)
  by_cases hbig : 2 ≤ (A.filter (fun x => N < x)).card
  · have hA' : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d := by
      intro a ha b hb c hc d hd habcd
      rcases hAS a ha c hc b hb d hd habcd with ⟨h1, -⟩ | ⟨h1, -⟩
      · left; exact h1
      · right; exact h1
    obtain ⟨B, hB, hBS', hcard⟩ := hN₀ N hN A hAsub hbig hA'
    have hBS : IsSidon (B : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ he
      rcases hBS' i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ he with h1 | h1
      · left; constructor <;> omega
      · right; constructor <;> omega
    have := le_F B hB hBS
    omega
  · push_neg at hbig
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => N < x)
    have hA' : (A.filter (fun x => ¬ N < x)) ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hAsub hx.1
      rw [Finset.mem_Icc] at this ⊢
      omega
    have hA'S : IsSidon ((A.filter (fun x => ¬ N < x) : Finset ℕ) : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ he
      exact hAS i₁ (Finset.mem_of_mem_filter _ hi₁) j₁ (Finset.mem_of_mem_filter _ hj₁)
        i₂ (Finset.mem_of_mem_filter _ hi₂) j₂ (Finset.mem_of_mem_filter _ hj₂) he
    have := le_F _ hA' hA'S
    omega
