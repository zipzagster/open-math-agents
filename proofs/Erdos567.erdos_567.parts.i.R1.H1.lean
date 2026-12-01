import OMAReductions.R_Erdos567_erdos_567_parts_i_R1

/-!
# Step H1 of the reduction Erdos567.erdos_567.parts.i.R1

Take `c = C₀` from H2. For an isolate-free `H`, every colouring `C` on `C₀` times the number of
adjacent ordered pairs `a < b` of `H` contains either the map `x ↦ v (x 0) (x 1) (x 2)`, an injective
homomorphism from `Q3` (adjacent cube vertices differ in exactly one bit, checked by `decide`), or an
injective map of `H` into the complement of `C`. So that number lies in the set defining
`graphRamsey Q3 H`, and the pair count is at most `|E(H)|` because `(a, b) ↦ s(a, b)` is injective.
-/

open SimpleGraph
open scoped Classical

namespace Erdos567Count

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

lemma cube_adj_cases : ∀ x y : Fin 3 → Bool, (hypercube 3).Adj x y →
    (y 0 = !x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) ∨ (y 0 = x 0 ∧ y 1 = !x 1 ∧ y 2 = x 2) ∨
      (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = !x 2) := by
  decide

end Erdos567Count

open Erdos567Count in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_i_R1.H1 := by
  intro h2
  obtain ⟨C₀, hC₀, hmain⟩ := h2
  refine ⟨C₀, by exact_mod_cast hC₀, ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  clear hdeg inst
  have hmem : graphRamsey Erdos567.Q3 H ≤
      C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hmain n H hiso C with ⟨v, hv, hva⟩ | ⟨g, hg, hga⟩
    · left
      refine ⟨⟨⟨fun x => v (x 0) (x 1) (x 2), fun {x y} h => ?_⟩, ?_⟩⟩
      · rcases cube_adj_cases x y h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · simp only [h0, h1, h2]; exact (hva _ _ _).1
        · simp only [h0, h1, h2]; exact (hva _ _ _).2.1
        · simp only [h0, h1, h2]; exact (hva _ _ _).2.2
      · intro x y hxy
        have := hv (a₁ := (x 0, x 1, x 2)) (a₂ := (y 0, y 1, y 2)) hxy
        simp only [Prod.mk.injEq] at this
        obtain ⟨e0, e1, e2⟩ := this
        funext i
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
    · right
      refine ⟨⟨⟨g, fun {u v} h => ?_⟩, hg⟩⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨hg.ne h.ne, hga u v h⟩
  calc (graphRamsey Erdos567.Q3 H : ℝ)
      ≤ ((C₀ * (Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card : ℕ) : ℝ) := by
        exact_mod_cast hmem
    _ ≤ C₀ * H.edgeSet.ncard := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast pairs_le_univ n H) (by positivity)
