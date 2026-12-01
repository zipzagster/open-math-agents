import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1

namespace Erdos1052Sniper80587

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2
  (component_dvd lift_odd_dvd prime_59649589127497217)

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let r := modPow m a fuel (e / 2)
      (r * r * (a ^ (e % 2))) % m

theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm

theorem modPow_modEq (m a fuel e : Nat) (he : e < 2 ^ fuel) :
    modPow m a fuel e ≡ a ^ e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [he0, modPow, Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e = 0
    · simp [he0, modPow, Nat.ModEq]
    · have hh : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e / 2)
      have hr : r ≡ a ^ (e / 2) [MOD m] := ih (e / 2) hh
      simp only [modPow, if_neg he0]
      change (r * r * a ^ (e % 2)) % m ≡ a ^ e [MOD m]
      calc
        (r * r * a ^ (e % 2)) % m ≡ r * r * a ^ (e % 2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a ^ e [MOD m] := by
          rw [← pow_add, ← pow_add]
          have heq : e / 2 + e / 2 + e % 2 = e := by omega
          rw [heq]

theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2 ^ fuel) :
    modPow m a fuel e = a ^ e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a ^ e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1 < n)
    (power : n - 1 < 2 ^ bits) (decomp : fs.prod = n - 1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n - 1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n - 1) / p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2 ^ bits) :
      (g : ZMod n) ^ e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g ^ e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n - 1) power).mpr check.1)
  intro p hp hd
  rw [← decomp] at hd
  obtain ⟨q, hq, d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n - 1) / p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)

set_option maxRecDepth 32768 in
theorem c6939437 : Nat.Prime 6939437 := by
  apply certify 6939437 2 23 [2, 2, 7, 139, 1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 7, 139, 1783] : List ℕ), q = 2 ∨ q = 7 ∨ q = 139 ∨ q = 1783 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c55515497 : Nat.Prime 55515497 := by
  apply certify 55515497 3 26 [2, 2, 2, 6939437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 6939437] : List ℕ), q = 2 ∨ q = 6939437 := by decide +kernel
    rcases h q hq with rfl | rfl
    · norm_num
    · exact c6939437
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c733803839347 : Nat.Prime 733803839347 := by
  apply certify 733803839347 2 40 [2, 3, 2203, 55515497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 3, 2203, 55515497] : List ℕ), q = 2 ∨ q = 3 ∨ q = 2203 ∨ q = 55515497 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact c55515497
  · decide +kernel

set_option maxRecDepth 32768 in
theorem prime_Q : Nat.Prime 5704689200685129054721 := by
  apply certify 5704689200685129054721 21 73 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347] : List ℕ),
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 12497 ∨ q = 733803839347 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact c733803839347
  · decide +kernel

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p ∣ n) (sp : s.Prime) (sn : s ∣ n) (distinct : p ≠ s)
    (cp : c.Prime) (c2 : c ≠ 2)
    (dc : c ∣ 1 + p ^ n.factorization p) (ds : c ∣ 1 + s ^ n.factorization s) : c ^ 2 ∣ n := by
  have sub : ({p, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl | m
    · exact Nat.mem_primeFactors.mpr ⟨pp, pn, h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp, sn, h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  rw [Finset.prod_pair distinct, prod_eq_two_mul h] at two
  have sq : c ^ 2 ∣ 2 * n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

set_option maxRecDepth 32768 in
theorem p114689 : Nat.Prime 114689 := by
  apply certify 114689 3 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] : List ℕ), q = 2 ∨ q = 7 := by decide +kernel
    rcases h q hq with rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p147457 : Nat.Prime 147457 := by
  apply certify 147457 10 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] : List ℕ), q = 2 ∨ q = 3 := by decide +kernel
    rcases h q hq with rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p163841 : Nat.Prime 163841 := by
  apply certify 163841 3 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] : List ℕ), q = 2 ∨ q = 5 := by decide +kernel
    rcases h q hq with rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p188417 : Nat.Prime 188417 := by
  apply certify 188417 3 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 23] : List ℕ), q = 2 ∨ q = 23 := by decide +kernel
    rcases h q hq with rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p319489 : Nat.Prime 319489 := by
  apply certify 319489 23 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] : List ℕ), q = 2 ∨ q = 3 ∨ q = 13 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p417793 : Nat.Prime 417793 := by
  apply certify 417793 5 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] : List ℕ), q = 2 ∨ q = 3 ∨ q = 17 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

abbrev Qval : ℕ := 5704689200685129054721
abbrev Fset : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

theorem dvd_Qpow_add_one (r bits e : ℕ) (hr : 0 < r) (he : e < 2 ^ bits)
    (hchk : (modPow r Qval bits e + 1) % r = 0) : r ∣ Qval ^ e + 1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [← Nat.mod_add_mod, ← modPow_correct r Qval bits e hr he]
  exact hchk

theorem not_dvd_Qpow_add_one (m bits e : ℕ) (hm : 0 < m) (he : e < 2 ^ bits)
    (hchk : (modPow m Qval bits e + 1) % m ≠ 0) : ¬ m ∣ Qval ^ e + 1 := by
  intro hd
  have h0 : (Qval ^ e + 1) % m = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [← Nat.mod_add_mod, ← modPow_correct m Qval bits e hm he] at h0
  exact hchk h0

theorem Qpow_add_one_mod4 (k : ℕ) : (Qval ^ k + 1) % 4 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, show Qval % 4 = 1 by norm_num, one_pow]
  norm_num

theorem Qpow_add_one_mod3 (k : ℕ) : (Qval ^ k + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, show Qval % 3 = 1 by norm_num, one_pow]
  norm_num

theorem Qpow_add_one_mod5 (k : ℕ) : (Qval ^ k + 1) % 5 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, show Qval % 5 = 1 by norm_num, one_pow]
  norm_num

theorem lift_Qpow {eQ x m : ℕ} (hm_pos : 0 < m) (heQ_eq : eQ = 4096 * x)
    (hx_mod : x % (2 * m) = m) : Qval ^ (4096 * m) + 1 ∣ Qval ^ eQ + 1 := by
  have he_mod : eQ % (2 * (4096 * m)) = 4096 * m := by
    have hdiv := Nat.div_add_mod x (2 * m)
    rw [hx_mod] at hdiv
    have hrew : eQ = 2 * (4096 * m) * (x / (2 * m)) + 4096 * m := by
      rw [heQ_eq]; nlinarith
    rw [hrew, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.lift_odd_dvd
    he_mod (dvd_refl _)

theorem exists_mod3_two_prime {D : ℕ} : D % 3 = 2 → ∃ q, q.Prime ∧ q ∣ D ∧ q % 3 = 2 := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hD
    let q := D.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ D := Nat.minFac_dvd D
    have hmul : q * (D / q) = D := Nat.mul_div_cancel' hqd
    have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have h0 : q % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ D := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd
        omega
      omega
    rcases hqmod with hq1 | hq2
    · have hdiv_mod : (D / q) % 3 = 2 := by
        have hm := congrArg (· % 3) hmul
        rw [Nat.mul_mod, hq1, hD] at hm
        omega
      have hlt : D / q < D := Nat.div_lt_self (by omega) hqp.one_lt
      obtain ⟨r, hrp, hrd, hr2⟩ := ih (D / q) hlt hdiv_mod
      exact ⟨r, hrp, dvd_trans hrd ⟨q, by rw [Nat.mul_comm]; exact hmul.symm⟩, hr2⟩
    · exact ⟨q, hqp, hqd, hq2⟩

theorem decomp_mod3_two {B r : ℕ} (hrp : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hB4 : B % 4 = 2) (hB3 : B % 3 = 2) (hr_dvd : r ∣ B) (hr_nsq : ¬ r ^ 2 ∣ B) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ r ∧ q % 3 = 2 ∧ q ∣ B := by
  have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop2r : Nat.Coprime 2 r :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp).mp hd).symm)
  have h2r : 2 * r ∣ B := hcop2r.mul_dvd_of_dvd_of_dvd h2B hr_dvd
  let D := B / (2 * r)
  have hB_eq : 2 * r * D = B := Nat.mul_div_cancel' h2r
  have hD_odd : ¬ 2 ∣ D := by
    rintro ⟨k, hk⟩
    have h4B : 4 ∣ B := ⟨r * k, by rw [← hB_eq, hk]; ring⟩
    clear * - hB4 h4B; omega
  have hD_nr : ¬ r ∣ D := by
    rintro ⟨k, hk⟩
    exact hr_nsq ⟨2 * k, by rw [← hB_eq, hk]; ring⟩
  have hD3 : D % 3 = 2 := by
    have hm := congrArg (· % 3) hB_eq
    rw [Nat.mul_mod, Nat.mul_mod 2 r, hr3, hB3] at hm
    have h4mod : (2 % 3 * 2) % 3 = 1 := by decide
    rw [h4mod, one_mul, Nat.mod_mod] at hm
    exact hm
  obtain ⟨q, hqp, hqD, hq3⟩ := exists_mod3_two_prime hD3
  exact ⟨q, hqp, fun h => hD_odd (h ▸ hqD), fun h => hD_nr (h ▸ hqD), hq3,
    dvd_trans hqD ⟨2 * r, by rw [Nat.mul_comm]; exact hB_eq.symm⟩⟩

theorem no_pow_256_odd {p r m u : ℕ} (hp : p.Prime) (hr9 : 9 ≤ r) (hu : u % 2 = 1)
    (hfull : ((2 : ZMod p) ^ m) ^ (2 ^ r) = 1)
    (hhalf : ((2 : ZMod p) ^ m) ^ (2 ^ (r - 1)) ≠ 1)
    (h256 : (2 : ZMod p) ^ (256 * u) = 1) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let g : ZMod p := (2 : ZMod p) ^ m
  have hord : orderOf g = 2 ^ ((r - 1) + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := r - 1) hhalf (by
      have hr_eq : (r - 1) + 1 = r := by omega
      simpa only [g, hr_eq] using hfull)
  have hg256 : g ^ (256 * u) = 1 := by
    dsimp [g]
    rw [← pow_mul, Nat.mul_comm m (256 * u), pow_mul, h256, one_pow]
  have hdvd : orderOf g ∣ 256 * u := orderOf_dvd_iff_pow_eq_one.mpr hg256
  rw [hord, show (r - 1) + 1 = r by omega] at hdvd
  have h512 : 512 ∣ 2 ^ r := by
    change 2 ^ 9 ∣ 2 ^ r
    exact Nat.pow_dvd_pow 2 hr9
  have h512u : 512 ∣ 256 * u := dvd_trans h512 hdvd
  omega

end Erdos1052Sniper80587

open Erdos1052Sniper80587

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H1
  dsimp only
  intro n z S hn hs floor h5 loc qS hq4096 hv cover
  let x := n.factorization Qval / 4096
  let A := Qval ^ (n.factorization Qval) + 1
  have hQp : Qval.Prime := prime_Q
  have hQn : Qval ∣ n := (dvd_pow_self Qval (by decide : 2 ≠ 0)).trans ((hs Qval).mp qS).2.2
  have heQ_eq : n.factorization Qval = 4096 * x := (Nat.mul_div_cancel' hq4096).symm
  have hA5 : A % 5 = 2 := Qpow_add_one_mod5 _
  have hA3 : A % 3 = 2 := Qpow_add_one_mod3 _
  have small_exp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hplt : p < 25000) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
    have hns : ¬ 2 ≤ n.factorization p := fun h2 =>
      (not_le_of_gt hplt) (floor p ((hs p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩))
    clear * - hpos hns; omega
  have forced_succ {r c : ℕ} (hrp : r.Prime) (hr2 : r ≠ 2) (hrA : r ∣ A)
      (hcp : c.Prime) (hc2 : c ≠ 2) (hclt : c < 25000) (hcout : c ∉ insert 16381 Fset)
      (hcr : c ∣ r + 1) : r ∈ S := by
    have hrn : r ∣ n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
        hn hQp hQn hrp hr2 hrA
    by_contra hrout
    have her1 : n.factorization r = 1 := by
      have hpos := hrp.factorization_pos_of_dvd hn.2.ne' hrn
      have hns : ¬ 2 ≤ n.factorization r := fun h2 =>
        hrout ((hs r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
      clear * - hpos hns; omega
    have hcn : c ∣ n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
        hn hrp hrn hcp hc2 (by simpa only [her1, pow_one] using hcr)
    have hec1 : n.factorization c = 1 := small_exp hcp hc2 hcn hclt
    exact hcout (loc c hcp hc2 hcn hec1 (by clear * - hclt; omega))
  have forced_mod3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpA : p ∣ A) (hp3 : p % 3 = 2) : p ∈ S := by
    have hpn : p ∣ n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
        hn hQp hQn hp hp2 hpA
    have hp5 : p ≠ 5 := by
      rintro rfl
      clear * - hA5 hpA; omega
    have he5 : n.factorization 5 = 1 := small_exp (by norm_num) (by norm_num) h5 (by norm_num)
    have hev : Even (n.factorization p) := by
      rcases Nat.even_or_odd (n.factorization p) with hev | hodd
      · exact hev
      · exfalso
        have h3p1 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by clear * - hp3; omega)
        have hd : p + 1 ∣ p ^ (n.factorization p) + 1 := by
          simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
        have h3p : 3 ∣ 1 + p ^ (n.factorization p) := by
          rw [Nat.add_comm]
          exact h3p1.trans hd
        have h35 : 3 ∣ 1 + 5 ^ (n.factorization 5) := by
          rw [he5]; norm_num
        have h3sq : 3 ^ 2 ∣ n :=
          collision hn hp hpn (by norm_num) h5 hp5 Nat.prime_three (by norm_num) h3p h35
        exact (by norm_num : ¬ 25000 ≤ 3) (floor 3 ((hs 3).mpr ⟨Nat.prime_three, by norm_num, h3sq⟩))
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
    obtain ⟨k, hk⟩ := hev
    have hge2 : 2 ≤ n.factorization p := by clear * - hpos hk; omega
    exact (hs p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2⟩
  have exclude_mod3_row {m r : ℕ} (hm_pos : 0 < m) (hrp : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
      (hr_dvd : r ∣ Qval ^ (4096 * m) + 1) (hr_nsq : ¬ r ^ 2 ∣ Qval ^ (4096 * m) + 1)
      (hx_mod : x % (2 * m) = m) : False := by
    have hBA : Qval ^ (4096 * m) + 1 ∣ A := lift_Qpow hm_pos heQ_eq hx_mod
    obtain ⟨q, hqp, hq2, hqr, hq3, hqB⟩ := decomp_mod3_two hrp hr2 hr3
      (Qpow_add_one_mod4 _) (Qpow_add_one_mod3 _) hr_dvd hr_nsq
    have hrS : r ∈ S := forced_mod3 hrp hr2 (hr_dvd.trans hBA) hr3
    have hqS : q ∈ S := forced_mod3 hqp hq2 (hqB.trans hBA) hq3
    have hrz := (cover r hrS (hr_dvd.trans hBA)).1
    have hqz := (cover q hqS (hqB.trans hBA)).1
    exact hqr (hqz.trans hrz.symm)
  have hx14 : x % 14 ≠ 7 := fun h =>
    exclude_mod3_row (m := 7) (by norm_num) p114689 (by norm_num) (by norm_num)
      (dvd_Qpow_add_one 114689 15 28672 (by norm_num) (by norm_num) (by decide +kernel))
      (by rw [pow_two]; exact not_dvd_Qpow_add_one (114689 * 114689) 15 28672 (by norm_num) (by norm_num) (by decide +kernel))
      h
  have hx40 : x % 40 ≠ 20 := fun h =>
    exclude_mod3_row (m := 20) (by norm_num) p163841 (by norm_num) (by norm_num)
      (dvd_Qpow_add_one 163841 17 81920 (by norm_num) (by norm_num) (by decide +kernel))
      (by rw [pow_two]; exact not_dvd_Qpow_add_one (163841 * 163841) 17 81920 (by norm_num) (by norm_num) (by decide +kernel))
      h
  have hx46 : x % 46 ≠ 23 := fun h =>
    exclude_mod3_row (m := 23) (by norm_num) p188417 (by norm_num) (by norm_num)
      (dvd_Qpow_add_one 188417 17 94208 (by norm_num) (by norm_num) (by decide +kernel))
      (by rw [pow_two]; exact not_dvd_Qpow_add_one (188417 * 188417) 17 94208 (by norm_num) (by norm_num) (by decide +kernel))
      h
  have hdvd_18 (h18 : x % 36 = 18) : 147457 ∣ A :=
    (dvd_Qpow_add_one 147457 17 73728 (by norm_num) (by norm_num) (by decide +kernel)).trans
      (lift_Qpow (m := 18) (by norm_num) heQ_eq h18)
  have hdvd_3 (h3 : x % 6 = 3) : 417793 ∣ A :=
    (dvd_Qpow_add_one 417793 14 12288 (by norm_num) (by norm_num) (by decide +kernel)).trans
      (lift_Qpow (m := 3) (by norm_num) heQ_eq h3)
  have not_in_F {c : ℕ} (h0 : c ≠ 16381) (h1 : c ≠ 3) (h2 : c ≠ 5) (h3 : c ≠ 7) (h4 : c ≠ 19)
      (h5' : c ≠ 31) (h6 : c ≠ 223) (h7 : c ≠ 607) (h8 : c ≠ 3967) (h9 : c ≠ 8191) : c ∉ insert 16381 Fset := by
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h4 rfl
    · exact h5' rfl
    · exact h6 rfl
    · exact h7 rfl
    · exact h8 rfl
    · exact h9 rfl
  have hx78 : x % 78 ≠ 39 := by
    intro h39
    have h3 : x % 6 = 3 := by clear * - h39; omega
    have h319A : 319489 ∣ A :=
      (dvd_Qpow_add_one 319489 18 159744 (by norm_num) (by norm_num) (by decide +kernel)).trans
        (lift_Qpow (m := 39) (by norm_num) heQ_eq h39)
    have h417A : 417793 ∣ A := hdvd_3 h3
    have h319S : 319489 ∈ S :=
      forced_succ p319489 (by norm_num) h319A (by norm_num : Nat.Prime 43) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have h417S : 417793 ∈ S :=
      forced_succ p417793 (by norm_num) h417A (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    have hz1 := (cover 319489 h319S h319A).1
    have hz2 := (cover 417793 h417S h417A).1
    exact absurd (hz1.trans hz2.symm) (by norm_num)
  have hz_of_18 (h18 : x % 36 = 18) : z = 147457 := by
    have h147S : 147457 ∈ S :=
      forced_succ p147457 (by norm_num) (hdvd_18 h18) (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact (cover 147457 h147S (hdvd_18 h18)).1.symm
  have hz_of_3 (h3 : x % 6 = 3) : z = 417793 := by
    have h417S : 417793 ∈ S :=
      forced_succ p417793 (by norm_num) (hdvd_3 h3) (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact (cover 417793 h417S (hdvd_3 h3)).1.symm
  have hS_iff : ∀ p ∈ S, p ∣ A ↔ (p = 147457 ∧ x % 36 = 18) ∨ (p = 417793 ∧ x % 6 = 3) := by
    intro p hpS
    constructor
    · intro hpA
      obtain ⟨hpz, t, htE, htz, htx⟩ := cover p hpS hpA
      simp only [Finset.mem_insert, Finset.mem_singleton] at htE
      rcases htE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hx14 (by change x % 14 = 7 at htx; exact htx))
      · exact Or.inl ⟨hpz.trans htz.symm, by change x % 36 = 18 at htx; exact htx⟩
      · exact False.elim (hx40 (by change x % 40 = 20 at htx; exact htx))
      · exact False.elim (hx46 (by change x % 46 = 23 at htx; exact htx))
      · exact False.elim (hx14 (by change x % 70 = 35 at htx; clear * - htx; omega))
      · exact False.elim (hx78 (by change x % 78 = 39 at htx; exact htx))
      · exact Or.inr ⟨hpz.trans htz.symm, by change x % 6 = 3 at htx; exact htx⟩
    · rintro (⟨rfl, h18⟩ | ⟨rfl, h3⟩)
      · exact hdvd_18 h18
      · exact hdvd_3 h3
  have hall_mod3 : ∀ p, p.Prime → p ≠ 2 → p ∣ A → p % 3 = 1 := by
    intro p hp hp2 hpA
    have hp_not3 : p % 3 ≠ 0 := by
      intro hp0
      have h3A : 3 ∣ A := dvd_trans (Nat.dvd_of_mod_eq_zero hp0) hpA
      clear * - hA3 h3A; omega
    have hp_not2 : p % 3 ≠ 2 := by
      intro hp32
      have hpS : p ∈ S := forced_mod3 hp hp2 hpA hp32
      rcases (hS_iff p hpS).mp hpA with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hp32
    clear * - hp_not3 hp_not2; omega
  have hcop_2A : Nat.Coprime (2 ^ padicValNat 2 n + 1) A := by
    by_contra hnc
    obtain ⟨p, hp, hp2pow, hpA⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hv_pos : 1 ≤ padicValNat 2 n := by clear * - hv; omega
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hpow_even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by clear * - hv_pos; omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow_even).mp hp2pow
      exact absurd (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
    have h2n : 2 ∣ n := dvd_of_one_le_padicValNat hv_pos
    have hpsq : p ^ 2 ∣ n := by
      refine collision hn Nat.prime_two h2n hQp hQn (by norm_num) hp hp2 ?_ ?_
      · rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm]
        exact hp2pow
      · simpa only [A, Nat.add_comm] using hpA
    have hpS : p ∈ S := (hs p).mpr ⟨hp, hp2, hpsq⟩
    let u := padicValNat 2 n / 128
    have hv_eq : padicValNat 2 n = 128 * u := by dsimp [u]; clear * - hv; omega
    have hu_odd : u % 2 = 1 := by dsimp [u]; clear * - hv; omega
    have h256_one : (2 : ZMod p) ^ (256 * u) = 1 := by
      have hz0 : ((2 ^ padicValNat 2 n + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp2pow
      rw [hv_eq] at hz0
      push_cast at hz0
      have hneg : (2 : ZMod p) ^ (128 * u) = -1 := eq_neg_of_add_eq_zero_left hz0
      calc (2 : ZMod p) ^ (256 * u)
          = ((2 : ZMod p) ^ (128 * u)) ^ 2 := by rw [← pow_mul]; ring_nf
        _ = (-1) ^ 2 := by rw [hneg]
        _ = 1 := by norm_num
    rcases (hS_iff p hpS).mp hpA with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · apply no_pow_256_odd p147457 (r := 11) (m := 9) (by norm_num) hu_odd _ _ h256_one
      · rw [← pow_mul]
        have hm := modPow_correct 147457 2 15 (9 * 2 ^ 11) (by norm_num) (by norm_num)
        have h1 : modPow 147457 2 15 (9 * 2 ^ 11) = 1 := by decide +kernel
        have hcast : ((2 ^ (9 * 2 ^ 11) : ℕ) : ZMod 147457) = ((1 : ℕ) : ZMod 147457) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← hm, h1])
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
      · rw [← pow_mul]
        intro heq
        have heq' : ((2 ^ (9 * 2 ^ 10) : ℕ) : ZMod 147457) = ((1 : ℕ) : ZMod 147457) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq
        have hm := modPow_correct 147457 2 15 (9 * 2 ^ 10) (by norm_num) (by norm_num)
        have hmod := (ZMod.natCast_eq_natCast_iff' (2 ^ (9 * 2 ^ 10)) 1 147457).mp heq'
        rw [← hm] at hmod
        revert hmod
        decide +kernel
    · apply no_pow_256_odd p417793 (r := 12) (m := 17) (by norm_num) hu_odd _ _ h256_one
      · rw [← pow_mul]
        have hm := modPow_correct 417793 2 17 (17 * 2 ^ 12) (by norm_num) (by norm_num)
        have h1 : modPow 417793 2 17 (17 * 2 ^ 12) = 1 := by decide +kernel
        have hcast : ((2 ^ (17 * 2 ^ 12) : ℕ) : ZMod 417793) = ((1 : ℕ) : ZMod 417793) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← hm, h1])
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
      · rw [← pow_mul]
        intro heq
        have heq' : ((2 ^ (17 * 2 ^ 11) : ℕ) : ZMod 417793) = ((1 : ℕ) : ZMod 417793) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq
        have hm := modPow_correct 417793 2 17 (17 * 2 ^ 11) (by norm_num) (by norm_num)
        have hmod := (ZMod.natCast_eq_natCast_iff' (2 ^ (17 * 2 ^ 11)) 1 417793).mp heq'
        rw [← hm] at hmod
        revert hmod
        decide +kernel
  exact ⟨⟨hx14, hx40, hx46, hx78⟩, ⟨hz_of_18, hz_of_3⟩, hS_iff, hall_mod3, hcop_2A⟩
