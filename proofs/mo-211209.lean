import OMAStatements.S_mo_211209

open SimpleGraph

namespace OMA.S_mo_211209

variable {V A : Type*} {G : SimpleGraph V} {u v : V}

/-- Retain all edges whose endpoints both carry one of the two specified colors. -/
private abbrev twoColorGraph (c : G.Coloring A) (a b : A) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private theorem twoColorGraph_le (c : G.Coloring A) (a b : A) :
    twoColorGraph c a b ≤ G := fun _ _ h => h.1

private theorem support_colors (c : G.Coloring A) (a b : A)
    (p : (twoColorGraph c a b).Walk u v) (hu : c u = a ∨ c u = b)
    {x : V} (hx : x ∈ p.support) : c x = a ∨ c x = b := by
  induction p with
  | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact hx.symm ▸ hu
  | cons h p ih =>
      rw [Walk.support_cons, List.mem_cons] at hx
      exact hx.elim (fun e => e.symm ▸ h.2.1) (ih h.2.2)

private theorem even_length_iff_same_color (c : G.Coloring A) (a b : A)
    (p : (twoColorGraph c a b).Walk u v) :
    Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | cons h p ih =>
      have hend := support_colors c a b p h.2.2 p.end_mem_support
      have hne := c.valid h.1
      rw [Walk.length_cons, Nat.even_add_one, ih]
      rcases h.2.1 with hx | hx <;> rcases h.2.2 with hy | hy <;>
        rcases hend with hz | hz <;> grind

/-- A shortest two-color walk between vertices of the palette is induced in the ambient graph. -/
private theorem shortest_two_color_walk_chordless (c : G.Coloring A) (a b : A)
    (p : (twoColorGraph c a b).Walk u v) (hu : c u = a ∨ c u = b)
    (hp : p.length = (twoColorGraph c a b).dist u v) :
    (p.mapLe (twoColorGraph_le c a b)).IsChordless := by
  let H := twoColorGraph c a b
  have hd (i : ℕ) (hi : i ≤ p.length) : H.dist u (p.getVert i) = i := by
    have ht := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
    rw [Walk.take_length, inf_eq_left.mpr hi] at ht
    exact ht.symm
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hxy
  rw [Walk.support_mapLe_eq_support] at hx hy
  have hxyH : H.Adj x y :=
    ⟨hxy, support_colors c a b p hu hx, support_colors c a b p hu hy⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hij : i ≠ j := fun h => hxy.ne (congrArg p.getVert h)
  have hdiff := hxyH.diff_dist_adj (u := u)
  rw [hd i hi, hd j hj] at hdiff
  have hnext : j = i + 1 ∨ i = j + 1 := by omega
  rw [Walk.edges_mapLe_eq_edges, p.mk_mem_edges_iff_exists]
  rcases hnext with rfl | rfl
  · exact ⟨i, by omega, rfl⟩
  · exact ⟨j, by omega, Sym2.eq_swap⟩

/-- Swapping the two colors on the component of one endpoint preserves proper coloring. -/
private theorem same_color_of_not_reachable (c : G.Coloring A)
    (h : ¬ (twoColorGraph c (c u) (c v)).Reachable u v) :
    ∃ c' : G.Coloring A, c' u = c' v := by
  classical
  let a := c u
  let b := c v
  let H := twoColorGraph c a b
  let swap := Equiv.swap a b
  let recolor (x : V) := if H.Reachable u x then swap (c x) else c x
  have boundary {x y : V} (hxy : G.Adj x y) (hx : H.Reachable u x)
      (hy : ¬ H.Reachable u y) : swap (c x) ≠ c y := by
    obtain ⟨p⟩ := hx
    have hcx := support_colors c a b p (.inl rfl) p.end_mem_support
    have hcy : ¬ (c y = a ∨ c y = b) := fun hc =>
      hy (p.reachable.trans (show H.Adj x y from ⟨hxy, hcx, hc⟩).reachable)
    rcases hcx with hx | hx
    · rw [hx, Equiv.swap_apply_left]
      exact fun he => hcy (.inr he.symm)
    · rw [hx, Equiv.swap_apply_right]
      exact fun he => hcy (.inl he.symm)
  refine ⟨Coloring.mk recolor ?_, ?_⟩
  · intro x y hxy
    by_cases hx : H.Reachable u x <;> by_cases hy : H.Reachable u y
    · simpa only [recolor, if_pos hx, if_pos hy] using swap.injective.ne (c.valid hxy)
    · simpa only [recolor, if_pos hx, if_neg hy] using boundary hxy hx hy
    · simpa only [recolor, if_neg hx, if_pos hy] using (boundary hxy.symm hy hx).symm
    · simpa only [recolor, if_neg hx, if_neg hy] using c.valid hxy
  · change recolor u = recolor v
    simp only [recolor, if_pos (Reachable.refl u : H.Reachable u u),
      if_neg (show ¬ H.Reachable u v from h)]
    exact Equiv.swap_apply_left (c u) (c v)

private theorem no_gadget {k : ℕ} (hg : IsGadget G k u v) : False := by
  obtain ⟨_, _, hk, heven, hdistinct⟩ := hg
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hk.le
  let H := twoColorGraph c (c u) (c v)
  by_cases hr : H.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    let q := p.mapLe (twoColorGraph_le c (c u) (c v))
    have hpath : q.IsPath := (p.isPath_of_length_eq_dist hp).mapLe _
    have hchordless : q.IsChordless := shortest_two_color_walk_chordless c _ _ p (.inl rfl) hp
    have hlength : Even p.length := by
      simpa only [q, Walk.length_mapLe] using heven q hpath hchordless
    exact hdistinct c ((even_length_iff_same_color c _ _ p).mp hlength)
  · obtain ⟨c', hsame⟩ := same_color_of_not_reachable c hr
    exact hdistinct c' hsame

end OMA.S_mo_211209

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211209.main) := by
  rintro ⟨⟨_, _, _, _, _, hg⟩, _⟩
  exact OMA.S_mo_211209.no_gadget hg
