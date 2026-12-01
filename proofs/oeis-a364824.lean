import OMAStatements.S_oeis_a364824

open OMA.S_oeis_a364824

private theorem nextPrime_spec (p : ℕ) : p + 1 < nextPrime p ∧ (nextPrime p).Prime := by
  unfold nextPrime
  exact ⟨Nat.le_nth_count Nat.infinite_setOfPred_prime (p + 2),
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩

private theorem two_le_term (n : ℕ) : 2 ≤ term n := by
  have h := (nextPrime_spec (prefixProduct n)).1
  unfold term
  omega

private theorem prefix_pos (n : ℕ) : 0 < prefixProduct n := by
  induction n with
  | zero => simp [prefixProduct]
  | succ n ih =>
    change 0 < prefixProduct n * term n
    exact Nat.mul_pos ih (by have := two_le_term n; omega)

private theorem term_dvd_prefix {i n : ℕ} (h : i < n) : term i ∣ prefixProduct n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change term i ∣ prefixProduct n * term n
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact dvd_mul_of_dvd_left (ih hlt) _
    · exact dvd_mul_left _ _

private theorem term_ne_of_lt {i n : ℕ} (h : i < n) : term i ≠ term n := by
  intro he
  have hdiv : term n ∣ prefixProduct n := he ▸ term_dvd_prefix h
  obtain ⟨hlt, hp⟩ := nextPrime_spec (prefixProduct n)
  have hsum : prefixProduct n + term n = nextPrime (prefixProduct n) := by
    unfold term
    omega
  have hsmall : term n < nextPrime (prefixProduct n) := by
    have := prefix_pos n
    omega
  have hd : term n ∣ nextPrime (prefixProduct n) := hsum ▸ dvd_add hdiv (dvd_refl _)
  rcases (Nat.dvd_prime hp).mp hd with h₁ | h₂
  · have := two_le_term n
    omega
  · omega

private theorem term_injective : Function.Injective term := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (term_ne_of_lt hij h)
  · exact hij
  · exact False.elim (term_ne_of_lt hij h.symm)

theorem OMA.solution : type_of% @OMA.S_oeis_a364824.main := by
  intro h n
  have hprime : Nat.nth Nat.Prime (primeRank n - 1) = term n := by
    simpa [primeRank] using Nat.nth_count (h n)
  have hex : ∃ i, term i = Nat.nth Nat.Prime (primeRank n - 1) := ⟨n, hprime.symm⟩
  have hfind : Nat.find hex = n :=
    term_injective ((Nat.find_spec hex).trans hprime)
  simp [position, hex, hfind]
