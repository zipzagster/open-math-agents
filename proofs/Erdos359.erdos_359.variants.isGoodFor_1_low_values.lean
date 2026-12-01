import FormalConjectures.ErdosProblems.«359»

/-!
Shorter proof by Riccardo Trezzi with OpenAI Codex, preserving the original
proof credit to carl2sheriff. Strong induction removes the second quantified
induction invariant from the prefix uniqueness argument.
-/

open Finset
namespace OMA359

def B (i : ℕ) : ℕ := [1,2,4,5,8,10,14,15].getD i 0

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma P : ∀ j < 7, B j < B (j+1) ∧
    (∀ a ≤ j, ∀ b ≤ j, B (j+1) ≠ ∑ i ∈ Icc a b, B i) ∧
    ∀ m < B (j+1), B j < m → ∃ a ≤ j, ∃ b ≤ j, m = ∑ i ∈ Icc a b, B i := by
  decide
end OMA359

open OMA359 in
theorem OMA.solution : type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have H (i) : i ≤ 7 → A i = B i := by
    induction i using Nat.case_strong_induction_on
    case _ => exact fun _ => hA.1
    case _ j ih =>
      intro hj
      obtain ⟨p,q,r⟩ := P j hj
      have h i (hi : i ≤ j) := ih i hi (by omega)
      have k a b (s : Icc a b ⊆ Iic j) : ∑ i ∈ Icc a b, A i = ∑ i ∈ Icc a b, B i :=
        sum_congr rfl fun i hi => h i (mem_Iic.mp (s hi))
      refine (hA.2.2 j).unique ⟨⟨h j le_rfl ▸ p, fun a b s => ?_⟩, fun m ⟨hm,t⟩ => not_lt.1 fun l => ?_⟩
      · rw [k a b s]
        rcases le_or_gt a b with e | e
        · have hb := mem_Iic.mp (s (right_mem_Icc.mpr e))
          exact q a (e.trans hb) b hb
        · simpa [Icc_eq_empty_of_lt e] using ((Nat.zero_le _).trans_lt p).ne'
      · obtain ⟨a,_,b,hb,e⟩ := r m l (h j le_rfl ▸ hm)
        have s : Icc a b ⊆ Iic j := Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb)
        exact t a b s (e.trans (k a b s).symm)
  rw [Set.image_congr (s := Set.Iic 7) (fun i hi => H i hi), show Set.Iic 7 = {0, 1, 2, 3, 4, 5, 6, 7} by ext; simp; omega]
  simp [Set.image_insert_eq, B]
