import OMAReductions.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1
-- Credit: @LordMike

/-!
The separable case. Monolithicity bounds the network weight of the whole space by its density,
so a countable network exists. In a compact Hausdorff space with a countable network N, for a
point x take, for each member n of N whose closure misses x, a closed neighbourhood of x missing
that closure; these countably many neighbourhoods meet in the point x alone, and compactness makes
their finite intersections a neighbourhood basis.
-/

open scoped Cardinal Topology

namespace OMA.R1FCMono

/-- In a compact Hausdorff space with a countable network every point has countable character. -/
lemma countablyGenerated_of_network {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {N : Set (Set X)} (hN : TopologicalSpace.IsNetwork N) (hNc : N.Countable) (x : X) :
    (𝓝 x).IsCountablyGenerated := by
  let C : Set (Set X) := {n | n ∈ N ∧ x ∉ closure n}
  have hCc : C.Countable := hNc.mono fun n hn => hn.1
  have : Countable C := hCc.to_subtype
  have hK : ∀ n : C, ∃ K ∈ 𝓝 x, IsClosed K ∧ K ⊆ (closure (n : Set X))ᶜ := fun n =>
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds n.2.2)
  choose K hKx hKc hKs using hK
  have hsub : (⋂ n, K n) ⊆ {x} := by
    intro y hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (Ne.symm hne)
    obtain ⟨n, hnN, hyn, hnV⟩ := hN hV y hyV
    have hxn : x ∉ closure n := by
      intro hx
      have h1 : (U ∩ n).Nonempty := mem_closure_iff.1 hx U hU hxU
      obtain ⟨z, hzU, hzn⟩ := h1
      exact Set.disjoint_left.1 hUV hzU (hnV hzn)
    have := hKs ⟨n, hnN, hxn⟩ (Set.mem_iInter.1 hy ⟨n, hnN, hxn⟩)
    exact this (subset_closure hyn)
  have heq : 𝓝 x = ⨅ n, Filter.principal (K n) := by
    refine le_antisymm (le_iInf fun n => Filter.le_principal_iff.2 (hKx n)) ?_
    intro W hW
    obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.1 hW
    obtain ⟨u, hu⟩ := (hV.isClosed_compl.isCompact).elim_finite_subfamily_closed K hKc (by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyV, hy⟩
      exact hyV (by rw [Set.mem_singleton_iff.1 (hsub hy)]; exact hxV))
    have hsubV : (⋂ i ∈ u, K i) ⊆ V := by
      intro y hy
      by_contra hyV
      have : y ∈ Vᶜ ∩ ⋂ i ∈ u, K i := ⟨hyV, hy⟩
      rw [hu] at this
      exact this
    refine Filter.mem_of_superset ?_ (hsubV.trans hVW)
    exact (Filter.biInter_finset_mem u).2 fun i _ =>
      Filter.mem_iInf_of_mem i (Filter.mem_principal_self _)
  rw [heq]
  infer_instance

/-- A separable monolithic space has a countable network. -/
lemma exists_countable_network (X : Type) [TopologicalSpace X] [Homogeneous.MonolithicSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ N : Set (Set X), TopologicalSpace.IsNetwork N ∧ N.Countable := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  have hnw := (Homogeneous.monolithicSpace_iff_networkWeight_closure_le X).1 inferInstance s
  obtain ⟨M, hM, hMc⟩ :=
    TopologicalSpace.exists_isNetwork_mk_add_aleph0_eq_networkWeight (X := closure s)
  let e : X ≃ₜ closure s :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hsd.closure_eq.symm)
  refine ⟨(e ⁻¹' ·) '' M, hM.preimage e.isInducing, Set.Countable.image ?_ _⟩
  rw [← Cardinal.le_aleph0_iff_set_countable]
  calc #M ≤ #M + ℵ₀ := le_self_add
    _ = _ := hMc
    _ ≤ #s + ℵ₀ := hnw
    _ = ℵ₀ := Cardinal.add_eq_right le_rfl hsc.le_aleph0 |>.trans rfl

end OMA.R1FCMono

open scoped Cardinal Topology in
theorem OMA.solution : OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1.H1 := by
  intro X t _ _ hne _ _
  obtain ⟨N, hN, hNc⟩ := OMA.R1FCMono.exists_countable_network X
  obtain ⟨x⟩ := hne
  exact ⟨x, OMA.R1FCMono.countablyGenerated_of_network hN hNc x⟩
