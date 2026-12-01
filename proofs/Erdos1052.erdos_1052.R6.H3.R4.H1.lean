import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4

open Finset OMA.R_Erdos1052_erdos_1052_R6_H3_R4 in
private lemma tele : ∀ (k j : ℕ) (T : Finset ℕ), T.card = k →
    (∀ x ∈ T, 6 * j + 7 ≤ x ∧ x % 6 = 1) →
    (6 * j + 1) * (∏ x ∈ T, (1 + x)) ^ 6 ≤ (6 * (j + k) + 1) * (∏ x ∈ T, x) ^ 6
  | 0, _, T, hc, _ => by simp [card_eq_zero.1 hc]
  | k + 1, j, T, hc, hT => by
    have hne := card_pos.1 (by omega : 0 < T.card)
    let m := T.min' hne
    have hm := min'_mem T hne
    obtain ⟨hm_ge, _⟩ := hT m hm
    let T' := T.erase m
    have ih := tele k (j + 1) T' (by dsimp [T']; rw [card_erase_of_mem hm, hc]; rfl) fun x hx => by
      obtain ⟨hne', hxT⟩ := mem_erase.1 hx
      have := lt_of_le_of_ne (min'_le T x hxT) hne'.symm
      obtain ⟨_, h1⟩ := hT x hxT; obtain ⟨_, h2⟩ := hT m hm
      exact ⟨by omega, h1⟩
    rw [show 6 * (j + 1) + 1 = 6 * j + 7 by ring, show j + 1 + k = j + (k + 1) by omega] at ih
    rw [← insert_erase hm, prod_insert (notMem_erase m T), prod_insert (notMem_erase m T), mul_pow, mul_pow]
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (6 * j + 7) ^ 7)
    have hstep : (6 * j + 1) * (6 * j + 8) ^ 6 ≤ (6 * j + 7) ^ 7 := by
      have : (6 * j + 7) ^ 7 = (6 * j + 1) * (6 * j + 8) ^ 6 +
        (21 * (6 * j) ^ 5 + 805 * (6 * j) ^ 4 + 12355 * (6 * j) ^ 3 +
         94899 * (6 * j) ^ 2 + 364791 * (6 * j) + 561399) := by ring
      omega
    have hpow := Nat.pow_le_pow_left (by nlinarith : (1 + m) * (6 * j + 7) ≤ m * (6 * j + 8)) 6
    calc (6 * j + 7) ^ 7 * ((6 * j + 1) * ((1 + m) ^ 6 * (∏ x ∈ T', (1 + x)) ^ 6))
        = (6 * j + 1) * ((1 + m) * (6 * j + 7)) ^ 6 * ((6 * j + 7) * (∏ x ∈ T', (1 + x)) ^ 6) := by ring
      _ ≤ (6 * j + 1) * (m * (6 * j + 8)) ^ 6 * ((6 * (j + (k + 1)) + 1) * (∏ x ∈ T', x) ^ 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) ih
      _ = (6 * j + 1) * (6 * j + 8) ^ 6 * ((6 * (j + (k + 1)) + 1) * (m ^ 6 * (∏ x ∈ T', x) ^ 6)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hstep

open Finset OMA.R_Erdos1052_erdos_1052_R6_H3_R4 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H1 := fun n hn ha50 hmod6 => by
  by_contra! hlt
  have hbal := upc_formula hn
  let a := padicValNat 2 n
  have hf2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff, hf2]; omega
  let P := n.primeFactors.erase 2
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  rw [← mul_prod_erase n.primeFactors _ h2, hf2] at hbal hnp
  let f p := p ^ n.factorization p
  have hinj : Set.InjOn f P := fun p hp q hq heq => by
    by_contra hpq
    have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
      (Nat.mem_primeFactors.1 (mem_erase.1 hp).2).1 (Nat.mem_primeFactors.1 (mem_erase.1 hq).2).1 hpq
    dsimp only [f] at heq; rw [heq, Nat.coprime_self] at hc
    have := (hmod6 q hq).1; omega
  let S := P.image f
  have hS : ∀ x ∈ S, 6 * 0 + 7 ≤ x ∧ x % 6 = 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; simpa using hmod6 p hp
  have ht := (tele S.card 0 S rfl hS).trans
    (Nat.mul_le_mul_right _ (by rw [zero_add, card_image_of_injOn hinj]; dsimp [P]; omega : 6 * (0 + S.card) + 1 ≤ 61))
  simp only [S, prod_image hinj, mul_zero, zero_add, one_mul] at ht
  let X := ∏ p ∈ P, f p
  have hX : 0 < X := prod_pos fun p hp => by have := (hmod6 p hp).1; dsimp [f]; omega
  have heq : (1 + 2 ^ a) * ∏ p ∈ P, (1 + f p) = 2 * 2 ^ a * X := by dsimp [X, f]; linarith
  have hi2 : 64 * (2 ^ a) ^ 6 ≤ 61 * (1 + 2 ^ a) ^ 6 := by
    refine Nat.le_of_mul_le_mul_right (c := X ^ 6) ?_ (by positivity)
    calc 64 * (2 ^ a) ^ 6 * X ^ 6 = ((1 + 2 ^ a) * ∏ p ∈ P, (1 + f p)) ^ 6 := by rw [heq]; ring
      _ = (1 + 2 ^ a) ^ 6 * (∏ p ∈ P, (1 + f p)) ^ 6 := by ring
      _ ≤ (1 + 2 ^ a) ^ 6 * (61 * X ^ 6) := Nat.mul_le_mul_left _ ht
      _ = 61 * (1 + 2 ^ a) ^ 6 * X ^ 6 := by ring
  have h2a : 1000 ≤ 2 ^ a := (by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega : 10 ≤ a))
  have hp6 := Nat.pow_le_pow_left (by omega : 1000 * (1 + 2 ^ a) ≤ 1001 * 2 ^ a) 6
  have hc : 64 * 1000 ^ 6 ≤ 61 * 1001 ^ 6 := by
    refine Nat.le_of_mul_le_mul_right (c := (2 ^ a) ^ 6) ?_ (by positivity)
    calc 64 * 1000 ^ 6 * (2 ^ a) ^ 6 = 1000 ^ 6 * (64 * (2 ^ a) ^ 6) := by ring
      _ ≤ 1000 ^ 6 * (61 * (1 + 2 ^ a) ^ 6) := Nat.mul_le_mul_left _ hi2
      _ = 61 * (1000 * (1 + 2 ^ a)) ^ 6 := by ring
      _ ≤ 61 * (1001 * 2 ^ a) ^ 6 := Nat.mul_le_mul_left _ hp6
      _ = 61 * 1001 ^ 6 * (2 ^ a) ^ 6 := by ring
  norm_num at hc
