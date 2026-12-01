import OMAStatements.S_mo_288872

open OMA.S_mo_288872

-- Original refutation and witness: @Solfanbtc (#42467).
private def M : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  ![![1, 2, 1, 1], ![2, 1, 1, 2], ![2, 1, 2, 2]]

private def A : Finset (MinorIndex 3 4) :=
  insert ({1}, {2}) <| Finset.univ.filter fun P =>
    P.1.card = 2 ∧ P.2.card = 2 ∧ ¬ ((1 : Fin 3) ∈ P.1 ∧ (2 : Fin 4) ∈ P.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288872.main) := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k, hk⟩ := h (ZMod 3) 3 4 M A (by decide +kernel) (by decide +kernel)
  have hA : A.card = 13 := by decide +kernel
  rw [hA] at hk
  obtain ⟨P, hP⟩ := Finset.card_pos.mp (show 0 < (permanentLayer M k).card by omega)
  have hrow := (Finset.mem_filter.mp hP).2.1
  have hmax : k ≤ 3 := by
    simpa [hrow] using Finset.card_le_univ P.1
  have hlevels : (permanentLayer M 0).card = 1 ∧ (permanentLayer M 1).card = 12 ∧
      (permanentLayer M 2).card = 12 ∧ (permanentLayer M 3).card = 3 := by decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := hlevels
  interval_cases k <;> omega
