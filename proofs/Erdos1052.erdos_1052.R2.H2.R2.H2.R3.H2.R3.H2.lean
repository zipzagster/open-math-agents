import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
import Mathlib
-- Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H2: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace Scratch1052R3H2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma odd_prime_factor_of_ordCompl_ne_one {t Y : ℕ}
    (hoc : ordCompl[2] (1 + t) ≠ 1)
    (hrough : ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) :
    let v := (ordCompl[2] (1 + t)).minFac
    v.Prime ∧ 3 ≤ v ∧ Y < v ∧ v ∣ ordCompl[2] (1 + t) ∧ v ∣ 1 + t := by
  intro v
  have hvP : v.Prime := Nat.minFac_prime hoc
  have hv_oc : v ∣ ordCompl[2] (1 + t) := Nat.minFac_dvd _
  have hv_1t : v ∣ 1 + t := dvd_trans hv_oc (Nat.ordCompl_dvd (1 + t) 2)
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hv_ne2 : v ≠ 2 := fun h => hnot2 (h ▸ hv_oc)
  have hv3 : 3 ≤ v := by have := hvP.two_le; omega
  have hvY : Y < v := by
    by_contra hle
    push Not at hle
    exact hrough ⟨v, Finset.mem_Icc.mpr ⟨hv3, hle⟩, hvP, hv_1t⟩
  exact ⟨hvP, hv3, hvY, hv_oc, hv_1t⟩

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ 2 * (2 ^ a * c) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h; omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h; omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma two_adic_budget {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
  have hrhs_eq : 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  rw [← hprod_fac]
  omega

theorem r3_h2 :
    ∀ c : ℕ, Odd c → ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ T : Finset ℕ, T ⊆ S →
        (∀ t ∈ T, ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s := by
  intro c hc Y hY a S b u _ hS hbal T hTS hTrough
  have hprod_dvd : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ q ∈ S, (1 + q) :=
    dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2)
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) hTS)
  have hdvd_all : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ 2 * b * (∏ q ∈ S, q) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd u
  have hsplit : (∏ s ∈ S.filter (fun s => ¬ Y < s), s) * (∏ s ∈ S.filter (fun s => Y < s), s) =
      ∏ q ∈ S, q := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun s => Y < s) (fun s => s)
    rw [mul_comm] at this
    exact this
  rw [← hsplit, ← Nat.mul_assoc] at hdvd_all
  have hcop_single : ∀ t ∈ T, ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p ≤ Y) →
      Nat.Coprime (ordCompl[2] (1 + t)) m := by
    intro t ht m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    let p := (Nat.gcd (ordCompl[2] (1 + t)) m).minFac
    have hpP : p.Prime := Nat.minFac_prime hg
    have hp_oc : p ∣ ordCompl[2] (1 + t) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_m : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_1t : p ∣ 1 + t := dvd_trans hp_oc (Nat.ordCompl_dvd (1 + t) 2)
    have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hp_ne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp_oc)
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpY : p ≤ Y := (hm p hpP hp_m).resolve_left hp_ne2
    exact hTrough t ht ⟨p, Finset.mem_Icc.mpr ⟨hp3, hpY⟩, hpP, hp_1t⟩
  have hcop_left : Nat.Coprime (∏ t ∈ T, ordCompl[2] (1 + t))
      (2 * b * ∏ s ∈ S.filter (fun s => ¬ Y < s), s) := by
    refine Nat.coprime_prod_left_iff.mpr fun t ht => hcop_single t ht _ ?_
    intro p hpP hpdvd
    rcases hpP.dvd_mul.mp hpdvd with h2b | hSsmall
    · rcases hpP.dvd_mul.mp h2b with h2 | hb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp h2)
      · rcases hpP.dvd_mul.mp hb with h2a | hpc
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp (hpP.dvd_of_dvd_pow h2a))
        · exact Or.inr (le_trans (Nat.le_of_dvd hc.pos hpc) hY)
    · obtain ⟨s, hs, hps⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hSsmall
      obtain ⟨hsS, hsle⟩ := Finset.mem_filter.mp hs
      have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hpP (hS s hsS).1).mp hps
      exact Or.inr (by omega)
  exact hcop_left.dvd_of_dvd_mul_left hdvd_all

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H2 := Scratch1052R3H2.r3_h2
