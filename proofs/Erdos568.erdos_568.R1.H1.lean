import OMAReductions.R_Erdos568_erdos_568_R1

/-!
# Step H1 of the reduction Erdos568.erdos_568.R1

Finite Ramsey (adapted from the merged proof of Erdos79.erdos_79) makes the set defining
`graphRamsey G H` nonempty, and restricting a colouring along `Fin.castLE` makes it upward closed,
so `graphRamsey G H ≤ M` gives the Ramsey alternative on `Fin M`. With `C₁ = ⌈c₁⌉₊` and
`C₂ = ⌈c₂⌉₊` this turns the tree and clique bounds into the embedding hypotheses of H2 for `G`
transported to `Fin (card V)`. The constant `C₀` of H2 then puts `C₀` times the number of adjacent
pairs `a < b` of `H` into the Ramsey set, and that count is at most `|E(H)|`.
-/

open scoped Classical

namespace E568

open SimpleGraph

theorem indepSetFree_comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← cliqueFree_compl] at h ⊢
  exact CliqueFree.comap
    (((Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

namespace Ramsey

/--
The Ramsey property on `n` vertices: every finite simple graph on `n` vertices contains
either a `k`-clique or an independent set of size `l`.
-/
def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (hprop : RamseyProperty k l n) :
    ∀ G : SimpleGraph α, ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := by
  intro G hbad
  let H : SimpleGraph (Fin n) := G.overFin hcard
  let e : G ≃g H := SimpleGraph.overFinIso (G := G) hcard
  have hcf : H.CliqueFree k := hbad.1.comap e.symm.toEmbedding.isContained
  have hcfCompl : Hᶜ.CliqueFree l := by
    have hGCompl : Gᶜ.CliqueFree l := by
      simpa [SimpleGraph.cliqueFree_compl] using hbad.2
    exact hGCompl.comap
      (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun e.symm.toEmbedding).isContained)
  have hif : H.IndepSetFree l := by
    simpa [SimpleGraph.cliqueFree_compl] using hcfCompl
  exact hprop H ⟨hcf, hif⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    hbad.1.comap (SimpleGraph.Embedding.comap f G).isContained
  have hif : (G.comap f).IndepSetFree l :=
    indepSetFree_comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

/-- Finite Ramsey's theorem, packaged as the existence of a size satisfying `RamseyProperty`. -/
theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  revert l
  induction k with
  | zero =>
      intro l
      refine ⟨0, ?_⟩
      intro G hbad
      simpa using hbad.1
  | succ k ih =>
      intro l
      induction l with
      | zero =>
          refine ⟨0, ?_⟩
          intro G hbad
          exact hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ l ihl =>
          rcases ih (l + 1) with ⟨m, hm⟩
          rcases ihl with ⟨n, hn⟩
          refine ⟨m + n + 1, ?_⟩
          intro G hbad
          classical
          let v : Fin (m + n + 1) := 0
          by_cases hdeg : m ≤ G.degree v
          · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
            have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
            have hcf : H.CliqueFree k := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNClique k t' := by
                simpa [H, t'] using
                  (SimpleGraph.IsNClique.of_induce
                    (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
              have hvt : ∀ b ∈ t', G.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              exact hbad.1 _ (ht'.insert hvt)
            have hif : H.IndepSetFree (l + 1) := by
              exact indepSetFree_comap
                (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
            exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
          · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
            have hcompdeg : n ≤ Gᶜ.degree v := by
              rw [G.degree_compl (v := v), Fintype.card_fin]
              omega
            have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) :=
              ramseyProperty_mono hcompdeg hn
            have hcf : H.CliqueFree (k + 1) := by
              exact hbad.1.comap
                (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained
            have hif : H.IndepSetFree l := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce
                    (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNIndepSet l t' := by
                simpa [H, t'] using
                  (SimpleGraph.isNIndepSet_induce
                    (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
              have ht'compl : Gᶜ.IsNClique l t' := by
                simpa using ht'
              have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
                simpa using ht'compl.insert hvt
              exact hbad.2 _ ht''
            exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩

end Ramsey

/-- Any graph on `α` is contained in the complete graph on `Fin (card α)`. -/
lemma le_complete {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.IsContained (completeGraph (Fin (Fintype.card α))) :=
  ⟨⟨⟨Fintype.equivFin α, fun {u v} h => by
      simpa [completeGraph, top_adj] using (Fintype.equivFin α).injective.ne h.ne⟩,
    (Fintype.equivFin α).injective⟩⟩

/-- Finiteness of graph Ramsey numbers. -/
lemma ramsey_finite {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) :
    ∃ N, ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ := by
  obtain ⟨N, hN⟩ := Ramsey.ramseyProperty_exists (Fintype.card α) (Fintype.card β)
  refine ⟨N, fun C => ?_⟩
  by_cases hc : C.CliqueFree (Fintype.card α)
  · right
    have hi : ¬ C.IndepSetFree (Fintype.card β) := fun hi => hN C ⟨hc, hi⟩
    rw [← cliqueFree_compl] at hi
    exact (le_complete H).trans ((not_cliqueFree_iff_top_isContained _).mp hi)
  · left
    exact (le_complete G).trans ((not_cliqueFree_iff_top_isContained _).mp hc)

lemma ramsey_up {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) {N M : ℕ} (hNM : N ≤ M)
    (h : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  intro C
  let f : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (C.comap f) with hG | hH
  · exact Or.inl (hG.trans (Embedding.comap f C).isContained)
  · right
    have hc : (C.comap f)ᶜ = Cᶜ.comap f := by
      ext x y
      simp [compl_adj, comap_adj, f.injective.ne_iff]
    rw [hc] at hH
    exact hH.trans (Embedding.comap f Cᶜ).isContained

lemma ramsey_of_le {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) {M : ℕ} (hle : graphRamsey G H ≤ M) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  have hmem : graphRamsey G H ∈
      {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ} :=
    Nat.sInf_mem (ramsey_finite G H)
  exact ramsey_up G H hle hmem

lemma sym2_inj_of_lt {α : Type*} [LinearOrder α] {a b c d : α} (hab : a < b) (hcd : c < d)
    (h : s(a, b) = s(c, d)) : (a, b) = (c, d) := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · subst h1; subst h2
    exact absurd (hab.trans hcd) (lt_irrefl _)

lemma pairs_le_univ (n : ℕ) (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card ≤
      H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun e : Fin n × Fin n => s(e.1, e.2))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact (SimpleGraph.mem_edgeSet H).mpr he.2
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact sym2_inj_of_lt he.1 he'.1 heq

end E568

open SimpleGraph E568 in
theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1.H1 := by
  intro h2 V _ G ⟨c₁, hc₁, htree⟩ ⟨c₂, hc₂, hclique⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  -- a copy of `G` gives the injective homomorphism of `G'`
  have toF : ∀ {N : ℕ} (C : SimpleGraph (Fin N)), G.IsContained C →
      ∃ f : Fin (Fintype.card V) → Fin N, Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v) := by
    intro N C ⟨φ⟩
    refine ⟨fun i => φ (e.symm i), φ.injective.comp e.symm.injective, fun u v h => ?_⟩
    exact φ.toHom.map_adj h
  have hyp1 : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin (Fintype.card V) → Fin (C₁ * n), Function.Injective f ∧
          ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧
          ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v)) := by
    refine ⟨⌈c₁⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₁).ne', ?_⟩
    intro n T hT C
    have hle : graphRamsey G T ≤ ⌈c₁⌉₊ * n := by
      have h1 := htree n T hT
      have h2 : c₁ * n ≤ (⌈c₁⌉₊ : ℝ) * n :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₁) (Nat.cast_nonneg n)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G T hle C with hG | hT
    · exact Or.inl (toF C hG)
    · obtain ⟨ψ⟩ := hT
      refine Or.inr ⟨ψ, ψ.injective, fun u v h => ?_⟩
      have := ψ.toHom.map_adj h
      rw [compl_adj] at this
      exact this.2
  have hyp2 : ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin (Fintype.card V) → Fin (C₂ * n ^ 2), Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v) := by
    refine ⟨⌈c₂⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₂).ne', ?_⟩
    intro n C
    have hle : graphRamsey G (completeGraph (Fin n)) ≤ ⌈c₂⌉₊ * n ^ 2 := by
      have h1 := hclique n
      have h2 : c₂ * (n : ℝ) ^ 2 ≤ (⌈c₂⌉₊ : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₂) (by positivity)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G (completeGraph (Fin n)) hle C with hG | hK
    · exact Or.inl (toF C hG)
    · obtain ⟨ψ⟩ := hK
      refine Or.inr ⟨Finset.univ.map ⟨ψ, ψ.injective⟩, by simp, ?_⟩
      intro u hu v hv huv
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have := ψ.toHom.map_adj (show (completeGraph (Fin n)).Adj a b from hab)
      rw [compl_adj] at this
      exact this.2
  obtain ⟨C₀, hC₀, hmain⟩ := h2 (Fintype.card V) G' hyp1 hyp2
  refine ⟨C₀, by exact_mod_cast hC₀, ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  clear hdeg inst
  have hmem : graphRamsey G H ≤
      C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hmain n H hiso C with ⟨f, hf, hfa⟩ | ⟨g, hg, hga⟩
    · left
      refine ⟨⟨⟨fun x => f (e x), fun {u v} h => hfa _ _ ?_⟩, hf.comp e.injective⟩⟩
      simpa [G'] using h
    · right
      refine ⟨⟨⟨g, fun {u v} h => ?_⟩, hg⟩⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨hg.ne h.ne, hga u v h⟩
  calc (graphRamsey G H : ℝ)
      ≤ ((C₀ * (Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card : ℕ) : ℝ) := by
        exact_mod_cast hmem
    _ ≤ C₀ * H.edgeSet.ncard := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast pairs_le_univ n H) (by positivity)
