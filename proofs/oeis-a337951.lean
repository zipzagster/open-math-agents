import OMAStatements.S_oeis_a337951

open OMA.S_oeis_a337951

theorem OMA.solution : type_of% @OMA.S_oeis_a337951.main := by
  have hp (k : ℕ) : 4 ^ k ≡ 4 ^ (k % 2) [MOD 5] := by
    calc
      _ = 4 ^ (k % 2) * (4 ^ 2) ^ (k / 2) := by
        simp only [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ _ [MOD 5] := by
        simpa using ((show 4 ^ 2 ≡ 1 [MOD 5] by decide).pow (k / 2)).mul_left (4 ^ (k % 2))
  have ht (s t : ℕ) : s * t / 2 % 2 = (s % 4 * (t % 4) % 4) / 2 := by
    rw [← Nat.mul_mod]
    omega
  have reduce (x : ℕ) (hx : x ≠ 0) :
      a x ≡ 4 ^ (x % 4 * ((x % 4 + 3) % 4) % 4 / 2) +
        4 ^ (x % 4 * ((x % 4 + 1) % 4) % 4 / 2) [MOD 5] := by
    simpa only [a, if_neg hx, ht, show (x - 1) % 4 = (x % 4 + 3) % 4 by omega,
      show (x + 1) % 4 = (x % 4 + 1) % 4 by omega] using
      (hp (x * (x - 1) / 2)).add (hp (x * (x + 1) / 2))
  intro n
  refine ⟨(reduce _ (by omega)).trans ?_, (reduce _ (by omega)).trans ?_,
    (reduce _ (by omega)).trans ?_⟩
  · rcases (show (2 * n + 1) % 4 = 1 ∨ (2 * n + 1) % 4 = 3 by omega) with h | h
    all_goals rw [h] <;> decide
  · rw [show (4 * n + 2) % 4 = 2 by omega]
    decide
  · rw [show (4 * n + 4) % 4 = 0 by omega]
    decide
