import OMAStatements.S_oeis_a203164
import Mathlib

open OMA.S_oeis_a203164 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203164.main := by
  have O n : products (n + 1) = ((products n).1 * digit n, (products n).2 * digit n + (products n).1) := rfl
  have F n : products (n + 4) = (24 * (products n).1, 24 * (products n).2 + 50 * (products n).1) := by
    have h k : digit k = digit (k % 4) := by simp [digit]
    simp only [O, h n, h (n + 1), h (n + 2), h (n + 3), Prod.mk.injEq]
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp [h, Nat.add_mod, digit] <;> constructor <;> ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, F]
    ring
  rw [mul_comm, show (1 - C 24 * X ^ 4 : ℤ⟦X⟧) ^ 2 = 1 - C 48 * X ^ 4 + C 576 * X ^ 8 by simp only [map_ofNat]; ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_X, coeff_mul_C, coeff_C_mul, coeff_C, a, F, -eq_intCast] <;> first | rfl | ring
