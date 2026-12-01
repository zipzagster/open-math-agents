import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R1.H1 | PR 95863 | by LB3 (claude-code, claude-opus-5-5)



open Finset

namespace LB2k3

theorem modsub : ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i := by
  intro n p i hip hin hd
  have h1 : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' hin).mpr hd
  have h2 : i % p = n % p := h1
  rw [← h2]
  exact Nat.mod_eq_of_lt hip

theorem padfac : ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p := by
  intro p m hp
  exact (Nat.factorization_def m hp).symm

theorem v2div : ∀ d e : ℕ, d ≠ 0 → d ∣ 2 * e → ¬ d ∣ e →
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 e + 1 := by
  intro d e hd h2 hne
  have he : e ≠ 0 := by
    rintro rfl
    exact hne (dvd_zero d)
  have h2e0 : 2 * e ≠ 0 := by omega
  have hfd : d.factorization ≤ (2 * e).factorization :=
    (Nat.factorization_le_iff_dvd hd h2e0).mpr h2
  have h2e : (2 * e).factorization = Nat.factorization 2 + e.factorization :=
    Nat.factorization_mul (by norm_num) he
  have hlt : e.factorization 2 < d.factorization 2 := by
    by_contra hcon
    replace hcon := Nat.not_lt.mp hcon
    apply hne
    rw [← Nat.factorization_le_iff_dvd hd he]
    intro q
    by_cases hq : q = 2
    · subst hq; exact hcon
    · have h3 := hfd q
      rw [h2e, Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
        Finsupp.single_apply, if_neg (Ne.symm hq)] at h3
      omega
  have hle : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have h3 := hfd 2
    rw [h2e, Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_apply, if_pos rfl] at h3
    omega
  have heq : d.factorization 2 = e.factorization 2 + 1 := by omega
  refine ⟨?_, ?_⟩
  · by_contra hn
    have := Nat.factorization_eq_zero_of_not_dvd hn
    omega
  · rw [padfac 2 d Nat.prime_two, padfac 2 e Nat.prime_two]
    exact heq

theorem kummer : ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card
      ≤ m.centralBinom.factorization p := by
  intro p m hp
  have hlog : Nat.log p (m + m) < 2 * m + 1 := by
    have := Nat.log_le_self p (m + m)
    omega
  have hfac := @Nat.factorization_choose' p m m (2 * m + 1) hp hlog
  have hcb : m.centralBinom = Nat.choose (m + m) m := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb, hfac]
  apply le_of_eq
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [two_mul]

end LB2k3


open Finset

namespace LB2k396

theorem a_log : ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n) := by
  intro n p j hp _ h
  apply Nat.le_log_of_pow_le hp.one_lt
  have : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

theorem b_icc : ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
  intro n p L hp hn hdvd j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hjL⟩ := hj
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdj : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjL) hdvd
  obtain ⟨k, hk⟩ := hdj
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  generalize n % p ^ j = r at hdm hlt ⊢
  have h3 : p ^ j * (n / p ^ j) < p ^ j * k := by rw [← hk]; omega
  have h4 : n / p ^ j < k := Nat.lt_of_mul_lt_mul_left h3
  have h5 : p ^ j * (n / p ^ j + 1) ≤ p ^ j * k := Nat.mul_le_mul_left _ h4
  rw [Nat.mul_add, Nat.mul_one, ← hk] at h5
  omega

theorem c_dig : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  have h1 : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  rw [h1, pow_succ]
  have h2 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [Nat.zero_le (n % p ^ r)]

theorem d_le1 : ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); nlinarith
  have h2 : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hq]
  have h3 : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h4 : (2 * (n % p ^ j)) / p ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  omega

theorem e_zero : ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0 := by
  intro n p hp _ j hj
  apply Nat.div_eq_of_lt
  have h1 : 2 * n < p ^ (Nat.log p (2 * n)).succ := Nat.lt_pow_succ_log_self hp.one_lt _
  have h2 : p ^ (Nat.log p (2 * n)).succ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  omega

theorem f_le2n : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n := by
  intro n p j _ _ h
  have : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

theorem g_mul_div : ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j :=
  fun n p j _ => Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)

end LB2k396

namespace LB3r4h2

theorem H1 : ∀ n p : ℕ, p.Prime → 2 < p →
    (∃ r : ℕ, p < 2 * ((n / p ^ r) % p)) →
    1 ≤ n.centralBinom.factorization p := by
  intro n p hp _ ⟨r, hr⟩
  obtain ⟨j, hj1, hj⟩ := LB2k396.c_dig p n hp ⟨r, by omega⟩
  have hjlt : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
  have hj2 : j < 2 * n + 1 := by omega
  have hmem : j ∈ (Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hj⟩
  have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
  have := LB2k3.kummer p n hp
  omega

end LB3r4h2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1.H1 := LB3r4h2.H1
