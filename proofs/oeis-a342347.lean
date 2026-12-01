import OMAStatements.S_oeis_a342347

-- Problem: oeis-a342347
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a342347.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A342347

def q : ℕ := 10 ^ 8
def B : ℕ := q ^ 4
def x : ℕ := 21881188 * (B - 1)
def y : ℕ := (B + 1) * x
def W : ℕ := q ^ 2 - q + 1
def M : ℕ := x * W

theorem formula_eight : 196930692 * ((10 ^ (2 ^ (8 - 3)) - 1) / 9) = x := by
  decide

theorem formula_nine : 196930692 * ((10 ^ (2 ^ (9 - 3)) - 1) / 9) = y := by
  decide

theorem witness_multiple : x ∣ M := ⟨W, rfl⟩

theorem witness_bounds : x < M ∧ M < y := by decide

-- The blocks are listed in the order used by Nat.digits, units first.
def d : List ℕ := [2, 1, 8, 8, 1, 1, 8, 7]
def e : List ℕ := d.reverse
def f : List ℕ := List.replicate 8 9

def xDigits : List ℕ := d ++ f ++ f ++ f ++ e
def mDigits : List ℕ := d ++ e ++ d ++ f ++ e ++ d ++ e

theorem digits_x : Nat.digits 10 x = xDigits := by
  change Nat.digits 10 (Nat.ofDigits 10 xDigits) = xDigits
  apply Nat.digits_ofDigits 10 (by decide)
  · decide
  · intro _
    exact (by decide : (2 : ℕ) ≠ 0)

theorem digits_M : Nat.digits 10 M = mDigits := by
  change Nat.digits 10 (Nat.ofDigits 10 mDigits) = mDigits
  apply Nat.digits_ofDigits 10 (by decide)
  · decide
  · intro _
    exact (by decide : (2 : ℕ) ≠ 0)

theorem next_le_witness : OMA.S_oeis_a342347.next x ≤ M := by
  apply Nat.sInf_le
  refine ⟨witness_multiple, witness_bounds.1, ?_, ?_⟩
  · rw [digits_M]
    decide
  · rw [digits_x, digits_M]
    decide

end A342347

open A342347 OMA.S_oeis_a342347

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342347.main) := by
  intro h
  have h8 : a 8 = x := (h 8 (by decide)).trans formula_eight
  have h9 : a 9 = y := (h 9 (by decide)).trans formula_nine
  have hstep : a 9 = OMA.S_oeis_a342347.next (a 8) := rfl
  rw [h9, h8] at hstep
  exact (Nat.not_le_of_gt witness_bounds.2) (hstep.le.trans next_le_witness)
