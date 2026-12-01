import OMAStatements.S_mo_264571
import Mathlib

open OMA.S_mo_264571

theorem OMA.solution : type_of% @OMA.S_mo_264571.main := by
  intro G _ _ H _
  let w := lowerWielandt G
  have hanti : Antitone w := antitone_nat_of_succ_le fun a =>
    (iInf₂_le (w a) le_rfl).trans ((iInf₂_le (w a) (.refl _)).trans inf_le_right)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite w
  obtain ⟨N, hN⟩ : ∃ N, w (N + 1) = w N := by
    rcases hij.lt_or_gt with h | h
    · exact ⟨i, le_antisymm (hanti (Nat.le_succ i)) (heq ▸ hanti h)⟩
    · exact ⟨j, le_antisymm (hanti (Nat.le_succ j)) (heq.symm ▸ hanti h)⟩
  have hc (k : ℕ) : w (N + k) = w N := by
    induction k with
    | zero => rfl
    | succ k ih => exact (show ⨅ (K : Subgroup G) (_ : w (N + k) ≤ K), wielandt K = w N by rw [ih]; exact hN)
  have hl : lastWielandt G = w N := le_antisymm (iInf_le _ N) <| le_iInf fun a => by
    rcases le_or_gt a N with h | h
    · exact hanti h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le; exact (hc k).ge
  exact (iInf_le w (N + 1)).trans (iInf₂_le (H ⊔ lastWielandt G) (hl ▸ le_sup_right))
