import OMAReductions.R_Erdos938_erdos_938_R1
import Mathlib

namespace OMA.Aux_Erdos938_erdos_938_R1_H1

open Nat

/-- Every number of the form `u^2 * v^3` is powerful. -/
lemma powerful_sq_mul_cube (u v : ℕ) : Nat.Powerful (u ^ 2 * v ^ 3) := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ u ^ 2 * v ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
  · have h1 : p ∣ u := hpp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
  · have h1 : p ∣ v := hpp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_left
      ((pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd h1 3)) _

/-- Golomb's representation: every powerful number is `u^2 * v^3`. -/
lemma golomb (n : ℕ) (h : Nat.Powerful n) : ∃ u v : ℕ, u ^ 2 * v ^ 3 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, by norm_num⟩
  have hn0 : n ≠ 0 := by omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn0).mp (h p hp)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

lemma powerful_infinite : (setOf Nat.Powerful).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨(n + 1) ^ 2 * 1 ^ 3, powerful_sq_mul_cube _ _, ?_⟩
  nlinarith

end OMA.Aux_Erdos938_erdos_938_R1_H1

open Nat OMA.Aux_Erdos938_erdos_938_R1_H1 in
theorem OMA.solution : OMA.R_Erdos938_erdos_938_R1.H1 := by
  rintro ⟨B, hB⟩
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range (B + 1)).powerset)
  rintro P ⟨hAP, k, rfl⟩
  have hinf := powerful_infinite
  have hmono : StrictMono (nth Powerful) := Nat.nth_strictMono hinf
  have hab : nth Powerful k < nth Powerful (k + 1) := hmono (by omega)
  have hbc : nth Powerful (k + 1) < nth Powerful (k + 2) := hmono (by omega)
  have hpa : Powerful (nth Powerful k) := Nat.nth_mem_of_infinite hinf k
  have hpb : Powerful (nth Powerful (k + 1)) := Nat.nth_mem_of_infinite hinf (k + 1)
  have hpc : Powerful (nth Powerful (k + 2)) := Nat.nth_mem_of_infinite hinf (k + 2)
  obtain ⟨a0, d, -, hset⟩ := hAP
  have hsum : nth Powerful k + nth Powerful (k + 2) = 2 * nth Powerful (k + 1) := by
    have ma : nth Powerful k ∈ {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < 3, a0 + n • d = x} := by
      rw [← hset]; simp
    have mb : nth Powerful (k + 1) ∈ {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < 3, a0 + n • d = x} := by
      rw [← hset]; simp
    have mc : nth Powerful (k + 2) ∈ {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < 3, a0 + n • d = x} := by
      rw [← hset]; simp
    obtain ⟨i, hi, hia⟩ := ma
    obtain ⟨j, hj, hjb⟩ := mb
    obtain ⟨l, hl, hlc⟩ := mc
    have hi' : i < 3 := by exact_mod_cast hi
    have hj' : j < 3 := by exact_mod_cast hj
    have hl' : l < 3 := by exact_mod_cast hl
    simp only [smul_eq_mul] at hia hjb hlc
    interval_cases i <;> interval_cases j <;> interval_cases l <;> omega
  have hc : nth Powerful (k + 2) ≤ B :=
    hB _ _ _ hab hbc hsum (golomb _ hpa) (golomb _ hpb) (golomb _ hpc) (by
      intro m ham hmc hmb u v huv
      have hpm : Powerful m := huv ▸ powerful_sq_mul_cube u v
      have hm : nth Powerful (count Powerful m) = m := Nat.nth_count hpm
      have h1 : k < count Powerful m := hmono.lt_iff_lt.mp (by rw [hm]; exact ham)
      have h2 : count Powerful m < k + 2 := hmono.lt_iff_lt.mp (by rw [hm]; exact hmc)
      have h3 : count Powerful m = k + 1 := by omega
      rw [h3] at hm
      exact hmb hm.symm)
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_range]
  rcases hx with rfl | rfl | rfl <;> omega
