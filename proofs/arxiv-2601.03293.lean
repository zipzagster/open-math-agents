import OMAStatements.S_arxiv_2601_03293

open OMA.S_arxiv_2601_03293

private instance (n k : ℕ) (x y : Fin n ⊕ Fin n) : Decidable ((genPetersen n k).Adj x y) := by
  unfold genPetersen; cases x <;> cases y <;> dsimp <;> infer_instance

private def gMap (m : ℕ) : Fin 7 ⊕ Fin 7 → Fin 7 ⊕ Fin 7
  | .inl i => .inr ⟨m * i.val % 7, Nat.mod_lt _ (by decide)⟩
  | .inr i => .inl ⟨m * i.val % 7, Nat.mod_lt _ (by decide)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03293.main) := by
  classical
  intro hm
  let e : genPetersen 7 3 ≃g genPetersen 7 2 := ⟨⟨gMap 2, gMap 4, by decide, by decide⟩, by decide⟩
  have heq : indepPoly (genPetersen 7 3) = indepPoly (genPetersen 7 2) := by
    unfold indepPoly; simp only [Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.finsetCongr e.toEquiv) _ _ fun S => ?_
    have hc : (∀ u ∈ Equiv.finsetCongr e.toEquiv S, ∀ v ∈ Equiv.finsetCongr e.toEquiv S, ¬ (genPetersen 7 2).Adj u v) ↔
        ∀ a ∈ S, ∀ b ∈ S, ¬ (genPetersen 7 3).Adj a b :=
      ⟨fun h a ha b hb hab => h (e a) (Finset.mem_map.2 ⟨a, ha, rfl⟩) (e b) (Finset.mem_map.2 ⟨b, hb, rfl⟩) (e.map_rel_iff.2 hab),
       fun h u hu v hv huv => by
         obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hv
         exact h a ha b hb (e.map_rel_iff.1 huv)⟩
    by_cases hS : ∀ a ∈ S, ∀ b ∈ S, ¬ (genPetersen 7 3).Adj a b
    · rw [if_pos hS, if_pos (hc.2 hS)]; simp [Equiv.finsetCongr_apply]
    · rw [if_neg hS, if_neg (mt hc.1 hS)]
  have h2 := (hm 7 2 (by decide) (by decide) (by decide)).2 ⟨1, rfl⟩
  rw [← heq, hm 7 3 (by decide) (by decide) (by decide)] at h2
  obtain ⟨m, h3⟩ := h2; omega
