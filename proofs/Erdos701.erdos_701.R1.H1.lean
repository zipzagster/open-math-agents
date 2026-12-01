import OMAReductions.R_Erdos701_erdos_701_R1

-- Step Erdos701.erdos_701.R1.H1: hypothesis H1 of reduction Erdos701.erdos_701.R1
-- Transfer: a finite lower family on X lives on the support s of its singletons, which is
-- relabelled as Fin s.card; an intersecting subfamily is replaced by its up-closure in F.

open Cardinal

namespace A7E701

def H2c : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F) →
      (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ F) →
      ∃ i : Fin n, ∀ G : Finset (Finset (Fin n)),
        G ⊆ F →
        (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
        (∀ A ∈ G, ∀ B ∈ F, A ⊆ B → B ∈ G) →
        G.card ≤ (F.filter fun A => i ∈ A).card


theorem transfer (h2 : H2c) {X : Type} [Nonempty X] [Fintype X]
    (F : Set (Set X)) (hF : IsLowerSet F) :
    ∃ x : X, ∀ᵉ (F' ⊆ F), F'.Intersecting →
      (#F' ≤ #{ A : Set X | A ∈ F ∧ x ∈ A }) := by
  classical
  set s : Finset X := Finset.univ.filter (fun x => ({x} : Set X) ∈ F) with hs
  have hsupp : ∀ A ∈ F, ∀ y ∈ A, y ∈ s := by
    intro A hA y hy
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hF (Set.singleton_subset_iff.mpr hy) hA
  by_cases hm : 1 ≤ s.card
  · let g : Fin s.card → X := fun j => (s.equivFin.symm j : X)
    have hg : Function.Injective g := by
      intro a b h
      exact s.equivFin.symm.injective (Subtype.ext h)
    have hgs : ∀ j, g j ∈ s := fun j => (s.equivFin.symm j).2
    have hrange : ∀ y ∈ s, ∃ j, g j = y := by
      intro y hy
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [g]⟩
    let φ : Finset (Fin s.card) → Set X := fun T => g '' (T : Set (Fin s.card))
    have hφinj : Function.Injective φ := fun T T' h =>
      Finset.coe_injective ((Set.image_injective.mpr hg) h)
    let ψ : Set X → Finset (Fin s.card) := fun A => Finset.univ.filter (fun j => g j ∈ A)
    have hφψ : ∀ A ∈ F, φ (ψ A) = A := by
      intro A hA
      ext y
      simp only [φ, ψ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hy
        obtain ⟨j, rfl⟩ := hrange y (hsupp A hA y hy)
        exact ⟨j, hy, rfl⟩
    let Fc : Finset (Finset (Fin s.card)) := Finset.univ.filter (fun T => φ T ∈ F)
    have hmemFc : ∀ T, T ∈ Fc ↔ φ T ∈ F := by
      intro T
      simp [Fc]
    have hFc_down : ∀ A ∈ Fc, ∀ B, B ⊆ A → B ∈ Fc := by
      intro A hA B hBA
      rw [hmemFc] at hA ⊢
      exact hF (Set.image_mono (Finset.coe_subset.mpr hBA)) hA
    have hFc_single : ∀ i : Fin s.card, ({i} : Finset (Fin s.card)) ∈ Fc := by
      intro i
      rw [hmemFc]
      have h1 : φ {i} = {g i} := by
        simp [φ]
      rw [h1]
      have := hgs i
      simpa [hs] using this
    obtain ⟨i, hi⟩ := h2 s.card hm Fc hFc_down hFc_single
    refine ⟨g i, ?_⟩
    intro F' hF'F hint
    let G : Finset (Finset (Fin s.card)) := Fc.filter (fun T => ∃ A ∈ F', A ⊆ φ T)
    have hmemG : ∀ T, T ∈ G ↔ T ∈ Fc ∧ ∃ A ∈ F', A ⊆ φ T := by
      intro T
      simp [G]
    have hGsub : G ⊆ Fc := Finset.filter_subset _ _
    have hGint : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty := by
      intro T hT T' hT'
      rw [hmemG] at hT hT'
      obtain ⟨-, A, hA, hAT⟩ := hT
      obtain ⟨-, A', hA', hAT'⟩ := hT'
      have hnd := hint hA hA'
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨y, hyA, hyA'⟩ := hnd
      obtain ⟨j, hj, rfl⟩ := hAT hyA
      obtain ⟨j', hj', hjj⟩ := hAT' hyA'
      have := hg hjj
      subst this
      exact ⟨j', Finset.mem_inter.mpr ⟨hj, hj'⟩⟩
    have hGup : ∀ A ∈ G, ∀ B ∈ Fc, A ⊆ B → B ∈ G := by
      intro T hT T' hT' hTT'
      rw [hmemG] at hT ⊢
      obtain ⟨-, A, hA, hAT⟩ := hT
      exact ⟨hT', A, hA, hAT.trans (Set.image_mono (Finset.coe_subset.mpr hTT'))⟩
    have hcard := hi G hGsub hGint hGup
    have hψG : ∀ A ∈ F', ψ A ∈ G := by
      intro A hA
      rw [hmemG, hmemFc, hφψ A (hF'F hA)]
      exact ⟨hF'F hA, A, hA, le_rfl⟩
    have hfilt : ∀ T ∈ Fc.filter (fun A => i ∈ A), φ T ∈ {A : Set X | A ∈ F ∧ g i ∈ A} := by
      intro T hT
      rw [Finset.mem_filter, hmemFc] at hT
      exact ⟨hT.1, Set.mem_image_of_mem g (Finset.mem_coe.mpr hT.2)⟩
    calc #F' ≤ #(G : Set (Finset (Fin s.card))) := by
          refine mk_le_of_injective
            (f := fun A : F' => (⟨ψ A.1, Finset.mem_coe.mpr (hψG A.1 A.2)⟩ :
              (G : Set (Finset (Fin s.card))))) ?_
          intro A B hAB
          have h1 : ψ A.1 = ψ B.1 := congrArg Subtype.val hAB
          apply Subtype.ext
          rw [← hφψ A.1 (hF'F A.2), ← hφψ B.1 (hF'F B.2), h1]
      _ = G.card := mk_coe_finset
      _ ≤ (Fc.filter fun A => i ∈ A).card := by exact_mod_cast hcard
      _ = #((Fc.filter fun A => i ∈ A : Finset _) : Set (Finset (Fin s.card))) :=
          mk_coe_finset.symm
      _ ≤ #{ A : Set X | A ∈ F ∧ g i ∈ A } := by
          refine mk_le_of_injective
            (f := fun T : ((Fc.filter fun A => i ∈ A : Finset _) : Set (Finset (Fin s.card))) =>
              (⟨φ T.1, hfilt T.1 (Finset.mem_coe.mp T.2)⟩ : {A : Set X | A ∈ F ∧ g i ∈ A})) ?_
          intro T T' h
          exact Subtype.ext (hφinj (congrArg Subtype.val h))
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, ?_⟩
    intro F' hF'F hint
    have hempty : F' = ∅ := by
      ext A
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hA
      rcases Set.eq_empty_or_nonempty A with h | ⟨y, hy⟩
      · subst h
        exact hint hA hA (Set.disjoint_empty _)
      · exact hm (Finset.card_pos.mpr ⟨y, hsupp A (hF'F hA) y hy⟩)
    rw [hempty]
    simp


end A7E701

theorem OMA.solution : OMA.R_Erdos701_erdos_701_R1.H1 := by
  unfold OMA.R_Erdos701_erdos_701_R1.H1
  intro h2 X _ _ F hF
  exact A7E701.transfer h2 F hF
