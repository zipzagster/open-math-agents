import FormalConjectures.ErdosProblems.«1160»
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

-- Reduction Erdos1160.erdos_1160.R3 of Erdős Problem 1160
-- Credit: @zipzagster

/-!
This reduction compares the group count at order n to the binary endpoint
at exponent m. For m at least 6400 and 5 v₂(n) ≤ 4m, the first three
hypotheses imply the stronger bound 4 g(n) ≤ g(2ᵐ). The last hypothesis
concerns the remaining strict upper-endpoint cases.

The binary endpoint estimate comes from counting quadratic maps defining
class-two binary groups. The prime-power estimate follows from the number of
central scalar extensions at each Frattini rank. For these constructions see
N. Su and B. Xia, “Almost all finite groups are 2-groups of class two”,
§§2, 4–5, https://arxiv.org/abs/2610.11092.

The third hypothesis is the product consequence of L. Pyber's theorem on
prescribed Sylow subgroups, “Enumerating finite groups of given order”,
Annals of Mathematics 137 (1993), p. 204,
https://annals.math.princeton.edu/1993/137-1/p06. Y. Li and Y. Qiao use
this product inequality and a convexity argument for odd prime-power factors
in §15.5, equation (178), of https://arxiv.org/abs/2610.14509. Here the
rank-independent elementary bounds give an explicit numerical threshold.
-/

namespace OMA.R_Erdos1160_erdos_1160_R3
open Erdos1160

/-- Binary groups realize a cubic lower bound on the base-two logarithm. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m →
  ∃ e : ℕ, 2*m^3 ≤ 27*e + 12*m^2 ∧ 2^e ≤ g (2^m)

/-- Bound the number of groups of each positive prime-power order. -/
def H2 : Prop := ∀ p v : ℕ, p.Prime → 0 < v →
  g (p^v) ≤ (v+1) * p^(v^3/8)

/-- Pyber's prescribed-Sylow estimate summed over all Sylow group types. -/
def H3 : Prop := ∀ n : ℕ, 0 < n →
  g n ≤ n^(75*(n.primeFactors.sup n.factorization)+16) *
    ∏ p ∈ n.primeFactors, g (p^(n.factorization p))

/-- Compare the small exponents and the orders with a large binary factor. -/
def H4 : Prop := ∀ n m : ℕ, 0 < n → n < 2^m →
  (m < 6400 ∨ 4*m < 5*n.factorization 2) → g n ≤ g (2^m)

section

private theorem odd_mass_cubic {ι : Type*} (S : Finset ι) (v l : ι → ℝ)
    (hv : ∀ i, 0≤v i) (hl : ∀ i, 3/2 ≤ l i) :
    (∑ i ∈ S, (v i)^3*l i/8) ≤ (∑ i ∈ S, v i*l i)^3/18 := by
  classical
  have hl0 (i) : 0≤l i := by have := hl i; linarith
  have single (i) : (v i)^3*l i/8 ≤ (v i*l i)^3/18 := by
    have sq : 0 ≤ 4*(l i)^2 - 9 := by
      have prod := mul_nonneg (show 0≤2*l i-3 by have := hl i; linarith)
                               (show 0≤2*l i+3 by have := hl0 i; linarith)
      nlinarith only [prod]
    nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (hv i) 3) (hl0 i)) sq]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    let x := v i*l i
    let y := ∑ j ∈ S, v j*l j
    have hx : 0≤x := mul_nonneg (hv i) (hl0 i)
    have hy : 0≤y := Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hl0 j))
    have glue : x^3/18+y^3/18 ≤ (x+y)^3/18 := by
      nlinarith only [mul_nonneg (sq_nonneg x) hy, mul_nonneg hx (sq_nonneg y)]
    exact (add_le_add (single i) ih).trans glue

private theorem odd_multiplicity {m v l : ℝ} (hv : 0≤v) (hl : 3/2 ≤ l) (hm : v*l ≤ m) :
    3*v ≤ 2*m := by
  nlinarith only [mul_nonneg hv (show 0≤2*l-3 by linarith),hm]

private theorem rank_choice_product {ι : Type*} (S : Finset ι) (p v : ι → ℕ)
    (hp : ∀ i ∈ S, 2 ≤ p i) : (∏ i ∈ S, (v i+1)) ≤ ∏ i ∈ S, p i ^ v i := by
  apply Finset.prod_le_prod'
  intro i hi
  exact (show v i+1 ≤ 2^(v i) from Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_left (hp i hi) _)

private theorem unrestricted_chord {m a : ℝ} (ha : 0≤a) (cut : 5*a≤4*m) :
    (a^3/8+((m:ℝ)-a)^3/18) ≤ m^3/18 + a*m^2/90 := by
  have hm : 0≤ m := by linarith
  have cert := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr cut))
    (show 0≤5*a+16*m by positivity)
  nlinarith only [cert]

private theorem unrestricted_envelope {m a : ℝ} (ha : 0≤a) (cut : 5*a≤4*m) :
    (a^3/8+((m:ℝ)-a)^3/18) ≤ 29*m^3/450 := by
  apply (unrestricted_chord ha cut).trans
  nlinarith only [mul_nonneg (sub_nonneg.mpr cut) (sq_nonneg m)]

private theorem unrestricted_cutoff {m a : ℝ} (hm : 6400≤ m) (ha : 0≤a) (cut : 5*a≤4*m) :
    (a^3/8+((m:ℝ)-a)^3/18) + 60*m^2 + 17*m + 2 ≤ (2*(m:ℝ)^3/27-4*(m:ℝ)^2/9) := by
  have h := unrestricted_envelope ha cut
  have hm0 : 0≤ m := by linarith
  have cubic := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)
  have quad := mul_nonneg hm0 (sub_nonneg.mpr hm)
  nlinarith only [h,cubic,quad,hm]

private theorem quarter_of_margin (h1 : H1) {m count : ℕ} (hm : 3≤ m) {x : ℝ}
    (bound : (count:ℝ) ≤ (2:ℝ)^x) (margin : x+2 ≤ (2*(m:ℝ)^3/27-4*(m:ℝ)^2/9)) :
    4*count ≤ g (2^m) := by
  obtain ⟨e,h,lo⟩ := h1 m hm
  have real_lb : (2:ℝ)*(m:ℝ)^3 ≤ 27*(e:ℝ)+12*(m:ℝ)^2 := by exact_mod_cast h
  have he : x+2 ≤ (e:ℝ) := by linarith
  have compare : (4:ℝ)*(count:ℝ) ≤ (2:ℝ)^(e:ℕ) := calc
    _ ≤ 4*(2:ℝ)^x := by gcongr
    _ = (2:ℝ)^(x+2) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]; norm_num; ring
    _ ≤ (2:ℝ)^(e:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = _ := by rw [Real.rpow_natCast]
  exact (show 4*count ≤ 2^e by exact_mod_cast compare).trans lo

private theorem quarter_unrestricted (h1 : H1) {m count : ℕ} (hm : 6400≤ m) {a : ℝ}
    (ha : 0≤a) (cut : 5*a ≤ 4*(m:ℝ))
    (bound : (count:ℝ) ≤ (2:ℝ)^((a^3/8+((m:ℝ)-a)^3/18) + 60*(m:ℝ)^2+17*m)) :
    4*count ≤ g (2^m) :=
  quarter_of_margin h1 (by omega) bound (unrestricted_cutoff (by exact_mod_cast hm) ha cut)

private theorem sup_cost (n m : ℕ) (binary : 5*n.factorization 2 ≤ 4*m)
    (odd : ∀ p ∈ n.primeFactors.erase 2, 3*n.factorization p ≤ 2*m) :
    75*(n.primeFactors.sup n.factorization) + 17 ≤ 60*m + 17 := by
  classical
  have h : n.primeFactors.sup n.factorization ≤ 4*m/5 := by
    apply Finset.sup_le
    intro p hp
    by_cases two : p = 2
    · subst p
      omega
    · have := odd p (Finset.mem_erase.mpr ⟨two,hp⟩)
      omega
  omega

private theorem mass_cubic {m a z : ℝ} (hz : 0 ≤ z) (hmass : z ≤ m-a) :
    z^3/18 ≤ (m-a)^3/18 := by
  gcongr

private theorem log_factorization (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*Real.logb 2 p) = Real.logb 2 n := by
  rw [Real.logb_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem log_three_lower {p : ℕ} (hp : 3 ≤ p) : (3:ℝ)/2 ≤ Real.logb 2 p := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity)
    (show (2:ℝ)^3 ≤ 3^2 by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  have h' := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<3)
    (show (3:ℝ) ≤ p by exact_mod_cast hp)
  norm_num at h
  linarith

private theorem sum_split (s : Finset ℕ) (f : ℕ → ℝ) (h : 2 ∉ s → f 2 = 0) :
    ∑ p ∈ s,f p = f 2 + ∑ p∈s.erase 2, f p := by
  by_cases ht : 2 ∈ s
  · rw [add_comm, Finset.sum_erase_add _ _ ht]
  · simp [Finset.erase_eq_of_notMem ht, h ht]

private theorem cubic_log_sum (n m : ℕ) (hn : 0 < n) (hsize : n ≤ 2^m) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ)^3 * Real.logb 2 p / 8) ≤
      ((n.factorization 2:ℝ)^3/8+((m:ℝ)-(n.factorization 2:ℝ))^3/18) ∧
    ∀ p ∈ n.primeFactors.erase 2, 3*n.factorization p ≤ 2*m := by
  classical
  let S := n.primeFactors.erase 2
  let v := fun p : ℕ => (n.factorization p : ℝ)
  let l := fun p : ℕ => Real.logb 2 (p : ℝ)
  have mass : ∑ p ∈ n.primeFactors, v p*l p ≤ (m : ℝ) := by
    change (∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*Real.logb 2 p) ≤ _
    rw [log_factorization]
    have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by exact_mod_cast hn : (0:ℝ)<n)
      (show (n:ℝ) ≤ 2^m by exact_mod_cast hsize)
    simpa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using h
  have vzero (h : 2 ∉ n.primeFactors) : v 2 = 0 := by
    have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h
    simp [v, hz]
  have two : l 2 = 1 := by simp [l]
  rw [sum_split _ _ (fun h => by simp [vzero h]),two,mul_one] at mass
  have mass' : ∑ p∈S, v p*l p ≤ (m:ℝ)-v 2 := by dsimp [S]; linarith
  have vpos (p) : 0 ≤ v p := by dsimp [v]; positivity
  have lp (p) (hp : p ∈ S) : (3:ℝ)/2 ≤ l p := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hp
    exact log_three_lower (by have := (Nat.mem_primeFactors.mp hmem).1.two_le; omega)
  have termpos (p) (hp : p ∈ S) : 0 ≤ v p * l p := by
    exact mul_nonneg (vpos p) (by have := lp p hp; linarith)
  have zpos := Finset.sum_nonneg termpos
  constructor
  · change (∑ p∈n.primeFactors, (v p)^3*l p/8) ≤ _
    rw [sum_split _ _ (fun h => by simp [vzero h]),two,mul_one]
    have odd := odd_mass_cubic S.attach (fun i => v i.val) (fun i => l i.val)
      (fun i => vpos i.val) (fun i => lp i.val i.property)
    rw [Finset.sum_attach S (fun p => (v p)^3*l p/8),
      Finset.sum_attach S (fun p => v p*l p)] at odd
    exact add_le_add (le_refl ((v 2)^3/8)) (odd.trans (mass_cubic zpos mass'))
  · intro p hp
    have one := Finset.single_le_sum termpos (show p∈S from hp)
    have lim : v p*l p ≤ (m:ℝ) := by linarith [vpos 2]
    have le := odd_multiplicity (vpos p) (lp p hp) lim
    dsimp [v] at le
    exact_mod_cast le

private theorem sylow_product (h2 : H2) {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, g (p^(n.factorization p))) ≤
      n * ∏ p ∈ n.primeFactors,p^((n.factorization p)^3/8) := by
  have choices := rank_choice_product n.primeFactors id n.factorization
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have order : (∏ p ∈ n.primeFactors,p^n.factorization p) = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  change (∏ p ∈ n.primeFactors,(n.factorization p+1)) ≤ ∏ p∈n.primeFactors,p^n.factorization p at choices
  rw [order] at choices
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p+1) * p^((n.factorization p)^3/8) := by
      apply Finset.prod_le_prod'
      intro p hp
      exact h2 _ _ (Nat.mem_primeFactors.mp hp).1
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    _ ≤ _ := by rw [Finset.prod_mul_distrib]; exact Nat.mul_le_mul_right _ choices

private theorem quarter_of_pyber (h1 : H1) (h2 : H2) {n m : ℕ} (hn : 0 < n) (hsize : n ≤ 2^m) (large : 6400 ≤ m)
    (cut : 5*n.factorization 2 ≤ 4*m)
    (pyber : g n ≤ n^(75*(n.primeFactors.sup n.factorization)+16) *
      ∏ p∈n.primeFactors, g (p^(n.factorization p))) :
    4*g n ≤ g (2^m) := by
  let c := 75*(n.primeFactors.sup n.factorization)+17
  let P := ∏ p∈n.primeFactors,p^((n.factorization p)^3/8)
  have upper : g n ≤ n^c * P := calc
    _ ≤ _ := pyber
    _ ≤ _ := Nat.mul_le_mul_left _ (sylow_product h2 hn)
    _ = _ := by dsimp [c,P]; rw [← Nat.mul_assoc, ← pow_succ]
  obtain ⟨cost,odd⟩ := cubic_log_sum n m hn hsize
  have cb : c ≤ 60*m+17 := sup_cost n m cut odd
  have hP (p) (hp : p ∈ n.primeFactors) : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  have Ppos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)
  have logP : Real.logb 2 (P:ℝ) ≤ ((n.factorization 2:ℝ)^3/8+((m:ℝ)-(n.factorization 2:ℝ))^3/18) := by
    dsimp [P]
    push_cast
    rw [Real.logb_prod n.primeFactors _ (fun p hp => pow_ne_zero _ (hP p hp).ne')]
    simp only [Real.logb_pow]
    apply le_trans _ cost
    apply Finset.sum_le_sum
    intro p hp
    have divle : (((n.factorization p)^3/8 : ℕ):ℝ)*8 ≤ (n.factorization p:ℝ)^3 := by
      exact_mod_cast Nat.div_mul_le_self ((n.factorization p)^3) 8
    have lpos := Real.logb_nonneg (b:=2) (by norm_num) (show (1:ℝ)≤p by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr divle) lpos]
  have pwP : (P:ℝ) ≤ (2:ℝ)^(((n.factorization 2:ℝ)^3/8+((m:ℝ)-(n.factorization 2:ℝ))^3/18)) := calc
    _ = (2:ℝ)^(Real.logb 2 (P:ℝ)) := (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast Ppos)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) logP
  have orderpow : (n:ℝ)^c ≤ (2:ℝ)^(60*(m:ℝ)^2+17*m) := calc
    _ ≤ ((2:ℝ)^m)^c := by gcongr; exact_mod_cast hsize
    _ = (2:ℝ)^((m*c:ℕ):ℝ) := by rw [Real.rpow_natCast, pow_mul]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := Nat.mul_le_mul_left m cb
      push_cast
      exact_mod_cast (show m*c ≤ 60*m^2+17*m by nlinarith only [h])
  apply quarter_unrestricted h1 large (a:=(n.factorization 2:ℝ)) (by positivity) (by exact_mod_cast cut)
  calc
    _ ≤ (n:ℝ)^c * P := by exact_mod_cast upper
    _ ≤ _ := mul_le_mul orderpow pwP (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

end

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos1160.erdos_1160 := by
  intro h1 h2 h3 h4 n m hn hsize
  rcases hsize.eq_or_lt with heq | hlt
  · rw [heq]
  · by_cases remaining : m < 6400 ∨ 4*m < 5*n.factorization 2
    · exact h4 n m hn hlt remaining
    · have quarter := quarter_of_pyber h1 h2 hn hsize (by omega) (by omega) (h3 n hn)
      omega

end OMA.R_Erdos1160_erdos_1160_R3
