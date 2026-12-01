import OMAStatements.S_arxiv_2611_29786

open OMA.S_arxiv_2611_29786 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29786.main := by
  intro V E c hc
  have key : ∀ Q : Set V, IsKernel E Q (kappa E c Q) := by
    intro Q
    have hsub : TSet E c Q ⊆ Phi E c Q (TSet E c Q) := by
      rintro x ⟨T, ⟨hT0, hT⟩, hx⟩
      obtain ⟨h1, h2, h3⟩ := hT hx
      refine ⟨h1, h2, fun y hy hxy => ?_⟩
      obtain ⟨z, hz, hyz⟩ := h3 y hy hxy
      exact ⟨z, ⟨T, ⟨hT0, hT⟩, hz⟩, hyz⟩
    have hsup : Phi E c Q (TSet E c Q) ⊆ TSet E c Q := by
      intro x hx
      refine ⟨Phi E c Q (TSet E c Q), ⟨fun y hy => ⟨hy.1, hy.2.1⟩, ?_⟩, hx⟩
      rintro y ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun w hw hyw => ?_⟩
      obtain ⟨z, hz, hwz⟩ := h3 w hw hyw
      exact ⟨z, hsub hz, hwz⟩
    have hT0 : ∀ x ∈ TSet E c Q, x ∈ Q ∧ c x = false := fun x hx =>
      ⟨(hsub hx).1, (hsub hx).2.1⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x (hx | hx)
      · exact (hT0 x hx).1
      · exact hx.1
    · rintro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hc x y hxy (by rw [(hT0 x hx).2, (hT0 y hy).2])
      · obtain ⟨z, hz, hyz⟩ := (hsub hx).2.2 y hy.1 hxy
        exact hy.2.2 z hz hyz
      · exact hx.2.2 y hy hxy
      · exact hc x y hxy (by rw [hx.2.1, hy.2.1])
    · intro x hxQ hxK
      cases hcx : c x with
      | true =>
        by_contra hno
        refine hxK (Or.inr ⟨hxQ, hcx, fun z hz hxz => hno ⟨z, Or.inl hz, hxz⟩⟩)
      | false =>
        by_contra hno
        refine hxK (Or.inl (hsup ⟨hxQ, hcx, fun y hy hxy => ?_⟩))
        by_contra hny
        have hcy : c y = true := by
          have := hc x y hxy
          rw [hcx] at this
          cases h : c y
          · exact absurd h.symm this
          · rfl
        exact hno ⟨y, Or.inr ⟨hy, hcy, fun z hz hyz => hny ⟨z, hz, hyz⟩⟩, hxy⟩
  exact ⟨key, fun Q => ⟨_, key Q⟩⟩
