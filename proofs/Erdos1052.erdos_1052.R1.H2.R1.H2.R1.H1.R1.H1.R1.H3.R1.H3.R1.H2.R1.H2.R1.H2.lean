import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! A finite divisibility and product certificate for the binary source in Erdős 1052. -/

-- Credit: @JacksonAHannan

namespace BinarySource

/-- Exponent bits are listed least significant first. -/
def exponent : List Bool → Nat
  | [] => 0
  | false :: tail => exponent tail + exponent tail
  | true :: tail => exponent tail + exponent tail + 1

def residue (base modulus : Nat) : List Bool → Nat
  | [] => 1 % modulus
  | bit :: tail =>
    let r := residue base modulus tail
    let square := r * r % modulus
    if bit then square * base % modulus else square

theorem residue_eq (base modulus : Nat) (bits : List Bool) :
    residue base modulus bits = base ^ exponent bits % modulus := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    have square : residue base modulus tail * residue base modulus tail % modulus =
        base ^ (exponent tail + exponent tail) % modulus := by
      rw [ih, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]
    cases bit
    · exact square
    · change (residue base modulus tail * residue base modulus tail % modulus) * base % modulus =
        base ^ (exponent tail + exponent tail + 1) % modulus
      rw [square, Nat.mod_mul_mod, Nat.pow_succ]

def fixedBits : List Bool := [false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, true]

theorem fixedExponent : exponent fixedBits = 52431360 := by decide

/-- Includes the 538-digit cofactor, without assuming that it is prime. -/
def fixedModuli : List Nat := [
  61441,
  2424833,
  6942721,
  12380161,
  3587745015951361,
  4661788185292801,
  3691447116284587622401,
  46396598092806903797761,
  162921417618471030507137658881,
  10259749374292951523157004642279801700591617,
  7455602825647884208337395736200454918783366342657,
  741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737,
  17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313,
  2245766254059890858824455393091485712162971498305206525495999789355794068860597629208547195281682813055975286065472146802278981673540746692360312454039521953375506290821215171250164853214619410774192841120954416850265991217446961268306523241737243473332849284368869188789820625874401994671842684768300455461420371010431168428609221628767051315106333730595480934051091192231716937026199340638931333255043655890365318321382608841749603867482608912988171928873440964913107634663183209663605326565717710905734988335150207845589724603950458881,
  209725441,
  838901761,
  31039365121,
  3809217664106497]

set_option maxRecDepth 8192 in
theorem fixedResidues : fixedModuli.all (fun p => residue 2 p fixedBits + 1 == p) = true := by
  decide

theorem fixed_dvd {p : Nat} (hp : p ∈ fixedModuli) : p ∣ 2 ^ 52431360 + 1 := by
  have hc := (List.all_eq_true.mp fixedResidues) p hp
  have hv : residue 2 p fixedBits + 1 = p := eq_of_beq hc
  rw [residue_eq, fixedExponent] at hv
  apply Nat.dvd_of_mod_eq_zero
  exact (Nat.mod_add_mod _ _ _).symm.trans (congrArg (fun r => r % p) hv |>.trans (Nat.mod_self p))

/-- A block covers natural indices from start up to start + 2^depth (exclusive). -/
def clearBlock (n : Nat) : Nat → Nat → Bool
  | 0, start => n % (1024 * (start + 1) + 1) != 0
  | depth + 1, start =>
    clearBlock n depth start && clearBlock n depth (start + 2 ^ depth)

theorem clearBlock_sound (n depth start i : Nat) (ok : clearBlock n depth start = true)
    (lo : start ≤ i) (hi : i < start + 2 ^ depth) :
    ¬ (1024 * (i + 1) + 1) ∣ n := by
  induction depth generalizing start i with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have he : i = start := by omega
    subst i
    change (n % (1024 * (start + 1) + 1) != 0) = true at ok
    simpa [Nat.dvd_iff_mod_eq_zero] using ok
  | succ d ih =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.pow_succ] at hi
    by_cases mid : i < start + 2 ^ d
    · exact ih start i left lo mid
    · exact ih (start + 2 ^ d) i right (by omega) (by omega)

def cofactor : Nat := 2245766254059890858824455393091485712162971498305206525495999789355794068860597629208547195281682813055975286065472146802278981673540746692360312454039521953375506290821215171250164853214619410774192841120954416850265991217446961268306523241737243473332849284368869188789820625874401994671842684768300455461420371010431168428609221628767051315106333730595480934051091192231716937026199340638931333255043655890365318321382608841749603867482608912988171928873440964913107634663183209663605326565717710905734988335150207845589724603950458881

set_option maxHeartbeats 5000000 in
theorem cofactor_block : clearBlock cofactor 13 0 = true := by decide

theorem cofactor_lower {q : Nat} (h : q ∣ cofactor) (h1 : 1 < q) (phase : q % 1024 = 1) :
    8388609 < q := by
  apply Classical.byContradiction
  intro small
  let i := q / 1024 - 1
  have he : 1024 * (i + 1) + 1 = q := by dsimp [i]; omega
  have hi : i < 8192 := by dsimp [i]; omega
  have hd := clearBlock_sound cofactor 13 0 i cofactor_block (Nat.zero_le _) hi
  rw [he] at hd
  exact hd h

def groupMembers : List Nat := [
  40961,
  838901761,
  209725441,
  31039365121,
  3809217664106497,
  61441,
  2424833,
  6942721,
  12380161,
  3587745015951361,
  4661788185292801,
  3691447116284587622401,
  46396598092806903797761,
  162921417618471030507137658881,
  10259749374292951523157004642279801700591617,
  7455602825647884208337395736200454918783366342657,
  741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737,
  17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313,
  6190081,
  436148433819087629]

def massLowerBounds : List Nat := [
  40961,
  838901761,
  209725441,
  31039365121,
  3809217664106497,
  61441,
  2424833,
  6942721,
  6190081,
  3587745015951361,
  4661788185292801,
  3691447116284587622401,
  436148433819087629,
  162921417618471030507137658881,
  10259749374292951523157004642279801700591617,
  7455602825647884208337395736200454918783366342657,
  741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737,
  17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313,
  8388609,
  40961]

theorem cofactor_phase : cofactor % 3 = 2 := by decide

theorem cofactor_independent : Nat.gcd cofactor groupMembers.prod = 1 := by decide

theorem mass_count : massLowerBounds.length = 20 := by decide

theorem mass_check :
    100000 * (massLowerBounds.map (fun q => q + 5)).prod <
      100033 * massLowerBounds.prod := by decide

theorem mass_threshold : 100033 * 2500 < (2501 * 100000 : Nat) := by decide

end BinarySource


namespace SourceSieve

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel+1, e => (e % 2 == 1) :: digits fuel (e/2)

theorem digits_value (fuel e : ℕ) (fit : e < 2^fuel) :
    BinarySource.exponent (digits fuel e) = e := by
  induction fuel generalizing e with
  | zero =>
    simp only [Nat.pow_zero] at fit
    change 0 = e
    omega
  | succ k ih =>
    rw [pow_succ] at fit
    have tail := ih (e/2) (by omega)
    by_cases odd : e % 2 = 1
    · simp only [digits, odd, beq_self_eq_true, BinarySource.exponent, tail]
      omega
    · have he : e % 2 = 0 := by omega
      simp only [digits, he, show ((0:ℕ) == 1) = false by decide, BinarySource.exponent, tail]
      omega

theorem in_factors {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (primes : ∀ t ∈ f, Nat.Prime t) (divides : q ∣ f.prod) : q ∈ f := by
  induction f with
  | nil => exact (hq.not_dvd_one divides).elim
  | cons p tail ih =>
    have ok : p.Prime ∧ ∀ t ∈ tail, Nat.Prime t := List.forall_mem_cons.mp primes
    rcases hq.dvd_mul.mp divides with first | rest
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ok.1).mp first
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih ok.2 rest)

end SourceSieve


namespace BinarySource

def modPower (width base p e : ℕ) : ℕ := residue base p (SourceSieve.digits width e)

theorem modPower_one {width base p e : ℕ} (hp : 1 < p) (he : e < 2^width) :
    (base : ZMod p)^e = 1 ↔ modPower width base p e = 1 := by
  rw [modPower, residue_eq, SourceSieve.digits_value _ _ he]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp] using
    ZMod.natCast_eq_natCast_iff' (base^e) 1 p

theorem lucas_checked {p : ℕ} (width base : ℕ) (f : List ℕ)
    (hp : 1 < p) (fit : p-1 < 2^width)
    (factors : p-1 = f.prod) (primes : ∀ t ∈ f, Nat.Prime t)
    (full : modPower width base p (p-1) = 1)
    (proper : f.all (fun q => modPower width base p ((p-1)/q) != 1) = true) : p.Prime := by
  apply lucas_primality p (base : ZMod p) ((modPower_one hp fit).mpr full)
  intro q prime divides one
  have check := List.all_eq_true.mp proper q (SourceSieve.in_factors prime f primes (factors ▸ divides))
  have value := (modPower_one hp ((Nat.div_le_self _ _).trans_lt fit)).mp one
  simp [value] at check

end BinarySource


namespace BinarySource



set_option maxRecDepth 8192 in
theorem prime_5387 : Nat.Prime 5387 := by
  apply lucas_checked 13 2 [2, 2693] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_5501 : Nat.Prime 5501 := by
  apply lucas_checked 13 2 [2, 2, 5, 5, 5, 11] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_5741 : Nat.Prime 5741 := by
  apply lucas_checked 13 2 [2, 2, 5, 7, 41] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_6703 : Nat.Prime 6703 := by
  apply lucas_checked 13 5 [2, 3, 1117] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_6827 : Nat.Prime 6827 := by
  apply lucas_checked 13 2 [2, 3413] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7237 : Nat.Prime 7237 := by
  apply lucas_checked 13 2 [2, 2, 3, 3, 3, 67] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7589 : Nat.Prime 7589 := by
  apply lucas_checked 13 2 [2, 2, 7, 271] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_8573 : Nat.Prime 8573 := by
  apply lucas_checked 14 2 [2, 2, 2143] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_11003 : Nat.Prime 11003 := by
  apply lucas_checked 14 2 [2, 5501] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_5501
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_11299 : Nat.Prime 11299 := by
  apply lucas_checked 14 3 [2, 3, 7, 269] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_11443 : Nat.Prime 11443 := by
  apply lucas_checked 14 2 [2, 3, 1907] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_11953 : Nat.Prime 11953 := by
  apply lucas_checked 14 5 [2, 2, 2, 2, 3, 3, 83] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_15661 : Nat.Prime 15661 := by
  apply lucas_checked 14 2 [2, 2, 3, 3, 3, 5, 29] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_17881 : Nat.Prime 17881 := by
  apply lucas_checked 15 7 [2, 2, 2, 3, 5, 149] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_21737 : Nat.Prime 21737 := by
  apply lucas_checked 15 6 [2, 2, 2, 11, 13, 19] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_26041 : Nat.Prime 26041 := by
  apply lucas_checked 15 13 [2, 2, 2, 3, 5, 7, 31] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_26813 : Nat.Prime 26813 := by
  apply lucas_checked 15 2 [2, 2, 6703] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_6703
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_31327 : Nat.Prime 31327 := by
  apply lucas_checked 15 6 [2, 3, 23, 227] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_39979 : Nat.Prime 39979 := by
  apply lucas_checked 16 3 [2, 3, 3, 2221] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_61441 : Nat.Prime 61441 := by
  apply lucas_checked 16 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_68659 : Nat.Prime 68659 := by
  apply lucas_checked 17 2 [2, 3, 11443] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_11443
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_136603 : Nat.Prime 136603 := by
  apply lucas_checked 18 2 [2, 3, 3, 7589] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_7589
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_159931 : Nat.Prime 159931 := by
  apply lucas_checked 18 3 [2, 3, 3, 5, 1777] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_167759 : Nat.Prime 167759 := by
  apply lucas_checked 18 7 [2, 37, 2267] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_173897 : Nat.Prime 173897 := by
  apply lucas_checked 18 3 [2, 2, 2, 21737] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_21737
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_204707 : Nat.Prime 204707 := by
  apply lucas_checked 18 2 [2, 19, 5387] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_5387
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_212923 : Nat.Prime 212923 := by
  apply lucas_checked 18 3 [2, 3, 3, 3, 3943] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_503911 : Nat.Prime 503911 := by
  apply lucas_checked 19 3 [2, 3, 3, 5, 11, 509] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_574727 : Nat.Prime 574727 := by
  apply lucas_checked 20 5 [2, 67, 4289] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_594163 : Nat.Prime 594163 := by
  apply lucas_checked 20 2 [2, 3, 3, 3, 11003] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_11003
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1199623 : Nat.Prime 1199623 := by
  apply lucas_checked 21 3 [2, 3, 17, 19, 619] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1746751 : Nat.Prime 1746751 := by
  apply lucas_checked 21 3 [2, 3, 5, 5, 5, 17, 137] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_checked 22 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_2865899 : Nat.Prime 2865899 := by
  apply lucas_checked 22 2 [2, 7, 204707] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_204707
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_5503867 : Nat.Prime 5503867 := by
  apply lucas_checked 23 3 [2, 3, 107, 8573] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_8573
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_6190081 : Nat.Prime 6190081 := by
  apply lucas_checked 23 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 31] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_6942721 : Nat.Prime 6942721 := by
  apply lucas_checked 23 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 113] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7376563 : Nat.Prime 7376563 := by
  apply lucas_checked 23 2 [2, 3, 3, 3, 136603] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_136603
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_8094811 : Nat.Prime 8094811 := by
  apply lucas_checked 23 3 [2, 3, 5, 47, 5741] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_5741
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_9446329 : Nat.Prime 9446329 := by
  apply lucas_checked 24 17 [2, 2, 2, 3, 3, 3, 101, 433] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_12380161 : Nat.Prime 12380161 := by
  apply lucas_checked 24 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 31] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_18395203 : Nat.Prime 18395203 := by
  apply lucas_checked 25 2 [2, 3, 7, 163, 2687] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_37785317 : Nat.Prime 37785317 := by
  apply lucas_checked 26 2 [2, 2, 9446329] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_9446329
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_40644377 : Nat.Prime 40644377 := by
  apply lucas_checked 26 3 [2, 2, 2, 71, 163, 439] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_45177623 : Nat.Prime 45177623 := by
  apply lucas_checked 26 5 [2, 7, 47, 68659] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_68659
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_54376541 : Nat.Prime 54376541 := by
  apply lucas_checked 26 2 [2, 2, 5, 17, 159931] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_159931
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_82488781 : Nat.Prime 82488781 := by
  apply lucas_checked 27 2 [2, 2, 3, 3, 3, 3, 3, 5, 11, 1543] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_93517631 : Nat.Prime 93517631 := by
  apply lucas_checked 27 7 [2, 5, 523, 17881] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_17881
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_123455153 : Nat.Prime 123455153 := by
  apply lucas_checked 27 3 [2, 2, 2, 2, 193, 39979] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_39979
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_150165479 : Nat.Prime 150165479 := by
  apply lucas_checked 28 7 [2, 149, 503911] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_503911
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_209725441 : Nat.Prime 209725441 := by
  apply lucas_checked 28 22 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6827] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_6827
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_370124189 : Nat.Prime 370124189 := by
  apply lucas_checked 29 2 [2, 2, 7, 23, 574727] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_574727
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_838901761 : Nat.Prime 838901761 := by
  apply lucas_checked 30 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6827] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_6827
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1084262953 : Nat.Prime 1084262953 := by
  apply lucas_checked 31 5 [2, 2, 2, 3, 45177623] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_45177623
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1706198771 : Nat.Prime 1706198771 := by
  apply lucas_checked 31 6 [2, 5, 31, 5503867] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_5503867
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_3412397543 : Nat.Prime 3412397543 := by
  apply lucas_checked 32 5 [2, 1706198771] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_1706198771
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7365290971 : Nat.Prime 7365290971 := by
  apply lucas_checked 33 10 [2, 3, 5, 17, 461, 31327] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_31327
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_12088361983 : Nat.Prime 12088361983 := by
  apply lucas_checked 34 6 [2, 3, 19, 37, 2865899] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_2865899
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_20474385259 : Nat.Prime 20474385259 := by
  apply lucas_checked 35 2 [2, 3, 3412397543] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_3412397543
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_20860160203 : Nat.Prime 20860160203 := by
  apply lucas_checked 35 2 [2, 3, 3, 3, 3, 7, 18395203] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_18395203
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_31039365121 : Nat.Prime 31039365121 := by
  apply lucas_checked 35 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 37, 6827] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_6827
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_41856465617 : Nat.Prime 41856465617 := by
  apply lucas_checked 36 3 [2, 2, 2, 2, 7, 7, 7, 487, 15661] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_15661
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_57377968091 : Nat.Prime 57377968091 := by
  apply lucas_checked 36 2 [2, 5, 4783, 1199623] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_1199623
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_72174509311 : Nat.Prime 72174509311 := by
  apply lucas_checked 37 3 [2, 3, 5, 11299, 212923] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_11299
    | exact prime_212923
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_204743852591 : Nat.Prime 204743852591 := by
  apply lucas_checked 38 11 [2, 5, 20474385259] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_20474385259
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7871739519977 : Nat.Prime 7871739519977 := by
  apply lucas_checked 43 3 [2, 2, 2, 26041, 37785317] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_26041
    | exact prime_37785317
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_17338437577121 : Nat.Prime 17338437577121 := by
  apply lucas_checked 44 3 [2, 2, 2, 2, 2, 5, 11, 1217, 8094811] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_8094811
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_47967509597083 : Nat.Prime 47967509597083 := by
  apply lucas_checked 46 2 [2, 3, 191, 41856465617] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_41856465617
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_116975551201423 : Nat.Prime 116975551201423 := by
  apply lucas_checked 47 3 [2, 3, 2647, 7365290971] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_7365290971
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  apply lucas_checked 51 26 [2, 2, 2, 3, 3, 5, 29, 101, 1084262953] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_1084262953
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_3587745015951361 : Nat.Prime 3587745015951361 := by
  apply lucas_checked 52 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 43, 123455153] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_123455153
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_3809217664106497 : Nat.Prime 3809217664106497 := by
  apply lucas_checked 52 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 593, 709, 6827] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_6827
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_4661788185292801 : Nat.Prime 4661788185292801 := by
  apply lucas_checked 53 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 41, 370124189] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_370124189
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_53531740710344629 : Nat.Prime 53531740710344629 := by
  apply lucas_checked 56 2 [2, 2, 3, 3, 31, 47967509597083] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_47967509597083
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_436148433819087629 : Nat.Prime 436148433819087629 := by
  apply lucas_checked 59 2 [2, 2, 11953, 167759, 54376541] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_11953
    | exact prime_167759
    | exact prime_54376541
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  apply lucas_checked 59 5 [2, 2, 3, 594163, 72174509311] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_594163
    | exact prime_72174509311
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_1392542208042011209 : Nat.Prime 1392542208042011209 := by
  apply lucas_checked 61 11 [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 7871739519977] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_7871739519977
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  apply lucas_checked 66 6 [2, 2, 3, 7, 514601075709020317] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_514601075709020317
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_3088888502468305782559 : Nat.Prime 3088888502468305782559 := by
  apply lucas_checked 72 3 [2, 3, 59, 163, 53531740710344629] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_53531740710344629
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_3691447116284587622401 : Nat.Prime 3691447116284587622401 := by
  apply lucas_checked 72 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 19, 23, 107, 229, 93517631] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_93517631
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_46396598092806903797761 : Nat.Prime 46396598092806903797761 := by
  apply lucas_checked 76 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7376563, 204743852591] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_7376563
    | exact prime_204743852591
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_47693050184150210064839 : Nat.Prime 47693050184150210064839 := by
  apply lucas_checked 76 11 [2, 17, 1657, 7237, 116975551201423] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_7237
    | exact prime_116975551201423
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_162921417618471030507137658881 : Nat.Prime 162921417618471030507137658881 := by
  apply lucas_checked 98 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 41, 3217, 150165479, 57377968091] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_150165479
    | exact prime_57377968091
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_10259749374292951523157004642279801700591617 : Nat.Prime 10259749374292951523157004642279801700591617 := by
  apply lucas_checked 143 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 257, 311, 20860160203, 47693050184150210064839] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_20860160203
    | exact prime_47693050184150210064839
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  apply lucas_checked 163 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 47, 82488781, 1143290228161321, 43226490359557706629] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_82488781
    | exact prime_1143290228161321
    | exact prime_43226490359557706629
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_16975143302271505426897585653131126520182328037821729720833840187223 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  apply lucas_checked 224 3 [2, 3, 3, 3, 13, 1531, 173897, 1746751, 12088361983, 1392542208042011209, 3088888502468305782559] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_173897
    | exact prime_1746751
    | exact prime_12088361983
    | exact prime_1392542208042011209
    | exact prime_3088888502468305782559
    | norm_num

set_option maxRecDepth 8192 in
theorem prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  apply lucas_checked 329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1129, 26813, 40644377, 17338437577121, 16975143302271505426897585653131126520182328037821729720833840187223] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact prime_26813
    | exact prime_40644377
    | exact prime_17338437577121
    | exact prime_16975143302271505426897585653131126520182328037821729720833840187223
    | norm_num

end BinarySource


namespace BinarySource

theorem prod_two_mod_three (xs : List ℕ) (phase : xs.prod % 3 = 2) :
    ∃ p ∈ xs, p % 3 = 2 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : x % 3 = 2
    · exact ⟨x, List.mem_cons_self, hx⟩
    have tail : xs.prod % 3 = 2 := by
      rw [List.prod_cons, Nat.mul_mod] at phase
      by_contra h
      have hx' : x % 3 = 0 ∨ x % 3 = 1 := by omega
      have ht : xs.prod % 3 = 0 ∨ xs.prod % 3 = 1 := by omega
      rcases hx' with h1 | h1 <;> rcases ht with h2 | h2 <;> simp [h1, h2] at phase
    obtain ⟨p, mem, hp⟩ := ih tail
    exact ⟨p, List.mem_cons_of_mem _ mem, hp⟩

theorem prime_two_mod_three {c : ℕ} (phase : c % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ c ∧ p % 3 = 2 := by
  have nonzero : c ≠ 0 := by omega
  obtain ⟨p, mem, residue⟩ := prod_two_mod_three c.primeFactorsList
    (by rwa [Nat.prod_primeFactorsList nonzero])
  exact ⟨p, Nat.prime_of_mem_primeFactorsList mem, Nat.dvd_of_mem_primeFactorsList mem, residue⟩

theorem order_phase {p t : ℕ} (prime : p.Prime) (hp : 2 < p)
    (d : p ∣ t^512+1) : p % 1024 = 1 := by
  have : Fact p.Prime := ⟨prime⟩
  have : Fact (2 < p) := ⟨hp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zero
  let x := (t : ZMod p)
  have half : x ^ (2^9 : ℕ) = -1 := by
    dsimp only [x]
    exact eq_neg_of_add_eq_zero_left zero
  have ord : orderOf x = 1024 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 9)
    · rw [half]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, half]; norm_num
  have nz : x ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by decide : (2^9 : ℕ) ≠ 0)] at half
    simp at half
  have period := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at period
  omega

set_option maxRecDepth 8192 in
theorem cofactor_prime :
    ∃ p, p.Prime ∧ p ∣ cofactor ∧ p % 3 = 2 ∧ 8388609 < p ∧ p ∉ groupMembers := by
  obtain ⟨p, prime, d, phase⟩ := prime_two_mod_three cofactor_phase
  have localFactor : cofactor ∣ 32768^512+1 := by apply Nat.dvd_of_mod_eq_zero; decide
  have hp : 2 < p := by
    have ne : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ (2 ∣ cofactor)) d
    exact lt_of_le_of_ne prime.two_le ne.symm
  refine ⟨p, prime, d, phase, cofactor_lower d prime.one_lt (order_phase prime hp (t := 32768) (d.trans localFactor)), ?_⟩
  intro mem
  have bad := Nat.dvd_gcd d (List.dvd_prod mem)
  rw [cofactor_independent] at bad
  exact prime.not_dvd_one bad

end BinarySource


namespace BinarySource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
  (below_min block_dvd unique_supply)

theorem repeated_of_not_simple {n r : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (pr : r.Prime) (odd : r ≠ 2) (dr : r ∣ n) (notOne : n.factorization r ≠ 1) : r ∈ S := by
  have positive := pr.factorization_pos_of_dvd good.2.ne' dr
  exact (hs r).mpr ⟨pr, odd, (pr.pow_dvd_iff_le_factorization good.2.ne').mpr (by omega)⟩

theorem repeated_of_exhausted {n r c s : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (least : ∀ p ∈ S, 40961 ≤ p)
    (pr : r.Prime) (odd : r ≠ 2) (dr : r ∣ n)
    (pc : c.Prime) (ps : s.Prime) (dc : c ∣ n) (ds : s ∣ n)
    (nc : c ≠ 2) (ns : s ≠ 2) (lc : c < 40961) (ls : s < 40961)
    (different : r ≠ s) (seed : c ∣ s+1) (target : c ∣ r+1) : r ∈ S := by
  apply repeated_of_not_simple good hs pr odd dr
  intro one
  have ms := ps.mem_primeFactors ds good.2.ne'
  have mr := pr.mem_primeFactors dr good.2.ne'
  have simple := below_min good hs least
  have block := unique_supply good pc nc (simple c (pc.mem_primeFactors dc good.2.ne') nc lc)
    ms mr different (by simpa only [simple s ms ns ls, pow_one] using seed)
  exact block (by simpa only [one, pow_one] using target)

theorem repeated_of_forbidden {n r c : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (pr : r.Prime) (odd : r ≠ 2) (dr : r ∣ n)
    (pc : c.Prime) (nc : c ≠ 2) (absent : ¬ c ∣ n) (target : c ∣ r+1) : r ∈ S := by
  apply repeated_of_not_simple good hs pr odd dr
  intro one
  exact absent (block_dvd good (pr.mem_primeFactors dr good.2.ne') pc nc
    (by simpa only [one, pow_one] using target))

theorem cofactor_repeats {n : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (least : ∀ p ∈ S, 40961 ≤ p) (three : 3 ∣ n) (five : 5 ∣ n)
    (dc : cofactor ∣ n) :
    ∃ p ∈ S, 8388609 < p ∧ p ∉ groupMembers := by
  obtain ⟨p, prime, divides, phase, large, fresh⟩ := cofactor_prime
  have mem := repeated_of_exhausted (c := 3) (s := 5) good hs least prime (by omega)
    (divides.trans dc) (by norm_num) (by norm_num) three five
    (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by omega)
  exact ⟨p, mem, large, fresh⟩

end BinarySource


namespace BinarySource

def weight (p : ℕ) : ℚ := 1 + 5 / (p : ℚ)

theorem weight_antitone {b p : ℕ} (positive : 0 < b) (lower : b ≤ p) :
    weight p ≤ weight b := by
  unfold weight
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast positive)
    (by exact_mod_cast lower)) _

/-- Each listed bound is witnessed by a different member of the finset. -/
inductive Witnesses : List ℕ → Finset ℕ → Prop
  | nil (S) : Witnesses [] S
  | cons {b p bs S} (mem : p ∈ S) (pos : 0 < b) (le : b ≤ p)
      (rest : Witnesses bs (S.erase p)) : Witnesses (b :: bs) S

theorem covered_mass {bs : List ℕ} {S : Finset ℕ} (w : Witnesses bs S)
    (least : ∀ p ∈ S, 40961 ≤ p) (slots : S.card ≤ bs.length + 1) :
    (∏ p ∈ S, weight p) ≤ (bs.map weight).prod * weight 40961 := by
  induction w with
  | nil S =>
    simp only [List.length_nil, Nat.zero_add] at slots
    simp only [List.map_nil, List.prod_nil, one_mul]
    by_cases empty : S = ∅
    · subst S
      norm_num [weight]
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨p, h⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      subst S
      simpa using weight_antitone (b := 40961) (by decide) (least p (by simp))
  | @cons b p bs S mem pos le rest ih =>
    have bound := ih (fun q h => least q (Finset.mem_of_mem_erase h)) (by
      rw [Finset.card_erase_of_mem mem]
      simp only [List.length_cons] at slots
      omega)
    rw [← Finset.mul_prod_erase S weight mem]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    apply mul_le_mul (weight_antitone pos le) bound
    · apply Finset.prod_nonneg
      intro q h
      unfold weight
      positivity
    · unfold weight
      positivity

set_option maxRecDepth 16384 in
theorem nineteen_bounds {S : Finset ℕ} (w : Witnesses (massLowerBounds.take 19) S)
    (least : ∀ p ∈ S, 40961 ≤ p) (slots : S.card ≤ 20) :
    (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 100033 / 100000 := by
  have bound := covered_mass w least (by exact slots)
  exact bound.trans (by decide +kernel)

end BinarySource


namespace BinarySource

theorem pack_bounds {chosen floors : List ℕ} {S : Finset ℕ} {q : ℕ}
    (fit : List.Forall₂ (fun p b => 0 < b ∧ b ≤ p) chosen floors)
    (distinct : chosen.Nodup) (incl : ∀ p ∈ chosen, p ∈ S)
    (fresh : q ∉ chosen) (last : q ∈ S) (large : 8388609 ≤ q) :
    Witnesses (floors ++ [8388609]) S := by
  induction fit generalizing S with
  | nil => exact .cons last (by decide) large (.nil _)
  | @cons p b ps bs bounds tail ih =>
    have nd := List.nodup_cons.mp distinct
    have neq : q ≠ p := fun h => fresh (List.mem_cons.mpr (Or.inl h))
    apply Witnesses.cons (incl p List.mem_cons_self) bounds.1 bounds.2
    apply ih nd.2
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, incl x (List.mem_cons_of_mem _ hx)⟩
      rintro rfl
      exact nd.1 hx
    · exact fun h => fresh (List.mem_cons_of_mem _ h)
    · exact Finset.mem_erase.mpr ⟨neq, last⟩

theorem child_of_missing {n r c : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (pr : r.Prime) (odd : r ≠ 2) (dr : r ∣ n) (absent : r ∉ S)
    (pc : c.Prime) (nc : c ≠ 2) (target : c ∣ r+1) : c ∣ n := by
  have one : n.factorization r = 1 := by
    by_contra contra
    exact absent (repeated_of_not_simple good hs pr odd dr contra)
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.block_dvd
    good (pr.mem_primeFactors dr good.2.ne') pc nc
  simpa only [one, pow_one] using target

theorem select_two {a b : ℕ} {S : Finset ℕ} (h : a ∈ S ∨ b ∈ S) :
    ∃ t ∈ S, t = a ∨ t = b := by
  rcases h with ha | hb
  · exact ⟨a, ha, Or.inl rfl⟩
  · exact ⟨b, hb, Or.inr rfl⟩

end BinarySource


namespace BinarySource

theorem fixed_into {n : ℕ} (fixed : (2^52431360+1 : ℕ) ∣ n) :
    ∀ p ∈ fixedModuli, p ∣ n := by
  intro p mem
  exact Nat.dvd_trans (fixed_dvd mem) fixed

end BinarySource


namespace BinarySource

set_option maxRecDepth 8192 in
theorem conditional_mass (largePrime : Nat.Prime 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n S good hs z companion least slots small seeds fixed
  have divides := fixed_into fixed
  have absent (c : ℕ) (pc : c.Prime) (low : c < 1899)
      (miss : c ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬ c ∣ n :=
    fun d => miss (small c pc d low)
  have forbidden (r c : ℕ) (pr : r.Prime) (odd : r ≠ 2) (dr : r ∣ n)
      (pc : c.Prime) (nc : c ≠ 2) (ac : ¬ c ∣ n) (hit : c ∣ r+1) : r ∈ S :=
    repeated_of_forbidden good hs pr odd dr pc nc ac hit
  obtain ⟨q, mq, lq, fq⟩ := cofactor_repeats good hs least (seeds 3 (by decide))
    (seeds 5 (by decide)) (divides cofactor (by decide))
  have m2 : 209725441 ∈ S := by
    exact forbidden _ 61 prime_209725441 (by decide) (divides 209725441 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have m3 : 31039365121 ∈ S := by
    exact forbidden _ 23 prime_31039365121 (by decide) (divides 31039365121 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have m4 : 3809217664106497 ∈ S := by
    exact repeated_of_exhausted (c := 7) (s := 223) good hs least prime_3809217664106497 (by decide) (divides 3809217664106497 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m5 : 61441 ∈ S := by
    exact repeated_of_exhausted (c := 31) (s := 991) good hs least prime_61441 (by decide) (divides 61441 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m6 : 2424833 ∈ S := by
    exact repeated_of_exhausted (c := 3) (s := 5) good hs least prime_2424833 (by decide) (divides 2424833 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m7 : 6942721 ∈ S := by
    exact forbidden _ 433 prime_6942721 (by decide) (divides 6942721 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have pair8 : 12380161 ∈ S ∨ 6190081 ∈ S := by
    by_cases mem : 12380161 ∈ S
    · exact Or.inl mem
    apply Or.inr
    have child := child_of_missing (c := 6190081) good hs prime_12380161 (by decide) (divides 12380161 (by decide)) mem prime_6190081 (by decide) (by decide)
    exact forbidden _ 23 prime_6190081 (by decide) child (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  obtain ⟨v8, m8, choice8⟩ := select_two pair8
  have m9 : 3587745015951361 ∈ S := by
    exact repeated_of_exhausted (c := 7) (s := 223) good hs least prime_3587745015951361 (by decide) (divides 3587745015951361 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m10 : 4661788185292801 ∈ S := by
    exact forbidden _ 53 prime_4661788185292801 (by decide) (divides 4661788185292801 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have m11 : 3691447116284587622401 ∈ S := by
    exact forbidden _ 11 prime_3691447116284587622401 (by decide) (divides 3691447116284587622401 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have pair12 : 46396598092806903797761 ∈ S ∨ 436148433819087629 ∈ S := by
    by_cases mem : 46396598092806903797761 ∈ S
    · exact Or.inl mem
    apply Or.inr
    have child := child_of_missing (c := 436148433819087629) good hs prime_46396598092806903797761 (by decide) (divides 46396598092806903797761 (by decide)) mem prime_436148433819087629 (by decide) (by decide)
    exact repeated_of_exhausted (c := 3) (s := 5) good hs least prime_436148433819087629 (by decide) child
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v12, m12, choice12⟩ := select_two pair12
  have m13 : 162921417618471030507137658881 ∈ S := by
    exact repeated_of_exhausted (c := 3) (s := 5) good hs least prime_162921417618471030507137658881 (by decide) (divides 162921417618471030507137658881 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m14 : 10259749374292951523157004642279801700591617 ∈ S := by
    exact forbidden _ 17 prime_10259749374292951523157004642279801700591617 (by decide) (divides 10259749374292951523157004642279801700591617 (by decide)) (by norm_num) (by decide)
      (absent _ (by norm_num) (by decide) (by decide)) (by decide)
  have m15 : 7455602825647884208337395736200454918783366342657 ∈ S := by
    exact repeated_of_exhausted (c := 3) (s := 5) good hs least prime_7455602825647884208337395736200454918783366342657 (by decide) (divides 7455602825647884208337395736200454918783366342657 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m16 : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ∈ S := by
    exact repeated_of_exhausted (c := 3) (s := 5) good hs least prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 (by decide) (divides 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m17 : 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313 ∈ S := by
    exact repeated_of_exhausted (c := 7) (s := 223) good hs least largePrime (by decide) (divides 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313 (by decide))
      (by norm_num) (by norm_num) (seeds _ (by decide)) (seeds _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let selected : List ℕ := [40961, 838901761, 209725441, 31039365121, 3809217664106497, 61441, 2424833, 6942721, v8, 3587745015951361, 4661788185292801, 3691447116284587622401, v12, 162921417618471030507137658881, 10259749374292951523157004642279801700591617, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737, 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313]
  apply nineteen_bounds _ least slots
  change Witnesses (massLowerBounds.take 18 ++ [8388609]) S
  apply pack_bounds (chosen := selected) (q := q)
  · rcases choice8 with rfl | rfl <;> rcases choice12 with rfl | rfl <;> decide
  · rcases choice8 with rfl | rfl <;> rcases choice12 with rfl | rfl <;> decide
  · simp [selected, z, companion, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17]
  · intro h
    have sub : selected.all (fun p => decide (p ∈ groupMembers)) = true := by
      rcases choice8 with rfl | rfl <;> rcases choice12 with rfl | rfl <;> decide
    exact fq (of_decide_eq_true (List.all_eq_true.mp sub q h))
  · exact mq
  · exact Nat.le_of_lt lq

end BinarySource


namespace BinaryECPP

variable {p : ℕ} [Fact p.Prime]

def pointCode {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

theorem pointCode_injective (W : WeierstrassCurve.Affine (ZMod p))
    (a1 : W.a₁ = 0) (a3 : W.a₃ = 0) : Function.Injective (pointCode (W := W)) := by
  intro P Q eq
  cases P with
  | zero => cases Q <;> simp_all [pointCode]
  | some x y h =>
    cases Q with
    | zero => simp [pointCode] at eq
    | some x' y' h' =>
      have pair := Option.some.inj eq
      have xx : x = x' := congrArg Prod.fst pair
      subst x'
      have signs : decide (y.val ≤ (-y).val) = decide (y'.val ≤ (-y').val) := congrArg Prod.snd pair
      have e := (W.equation_iff x y).mp h.1
      have e' := (W.equation_iff x y').mp h'.1
      simp only [a1, a3, zero_mul, add_zero] at e e'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans e'.symm) with yy | yy
      · subst y'; rfl
      · have yy' : y' = -y := by rw [yy, neg_neg]
        rw [yy', neg_neg] at signs
        have veq : y.val = (-y).val := by
          by_cases lo : y.val ≤ (-y).val
          · have rev : (-y).val ≤ y.val := of_decide_eq_true (signs.symm.trans (decide_eq_true lo))
            omega
          · have rev : (-y).val ≤ y.val := by omega
            exact (lo (of_decide_eq_true (signs.trans (decide_eq_true rev)))).elim
        have equal : y = y' := ZMod.val_injective p (yy' ▸ veq)
        cases equal
        rfl

theorem curve_card_le (W : WeierstrassCurve.Affine (ZMod p)) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    Nat.card W.Point ≤ 2*p+1 := by
  have bound := Nat.card_le_card_of_injective _ (pointCode_injective W h1 h3)
  simpa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm]
    using bound

/-- A point of prime order above the elementary curve bound excludes any small divisor. -/
theorem prime_of_curve_witnesses {n q : ℕ} (hn : 1 < n) (hq : q.Prime)
    (large : 2 * Nat.sqrt n + 1 < q)
    (witness : ∀ (p : ℕ) [Fact p.Prime], p ∣ n →
      ∃ W : WeierstrassCurve.Affine (ZMod p), W.a₁ = 0 ∧ W.a₃ = 0 ∧
        ∃ T : W.Point, T ≠ 0 ∧ q • T = 0) : n.Prime := by
  by_contra composite
  let p := n.minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨W, h1, h3, T, nz, torsion⟩ := witness p (Nat.minFac_dvd n)
  have : Finite W.Point := Finite.of_injective _ (pointCode_injective W h1 h3)
  have ord : addOrderOf T = q := addOrderOf_eq_prime torsion nz
  have ordle : addOrderOf T ≤ Nat.card W.Point := addOrderOf_le_card
  have bound := ordle.trans (curve_card_le W h1 h3)
  rw [ord] at bound
  have small : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by
    simpa [p, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) composite)
  omega

end BinaryECPP


namespace BinaryECPP

structure Triple (R : Type*) where
  x : R
  y : R
  z : R
  deriving DecidableEq

def chord {R : Type*} [CommRing R] (P Q : Triple R) (h d : R) : Triple R :=
  let dd := d*d
  let D := dd*P.z*Q.z
  let X := h*h*P.z*Q.z - dd*(P.x*Q.z+Q.x*P.z)
  ⟨X*d*P.z, h*(P.x*D-X*P.z)-d*P.y*D, d*P.z*D⟩

def doublePoint {R : Type*} [CommRing R] (a : R) (P : Triple R) : Triple R :=
  chord P P (3*P.x*P.x+a*P.z*P.z) (2*P.y*P.z)

def addPoint {R : Type*} [CommRing R] (P Q : Triple R) : Triple R :=
  chord P Q (P.y*Q.z-Q.y*P.z) (P.x*Q.z-Q.x*P.z)

def walk {R : Type*} [CommRing R] (a : R) (base : Triple R) : List Bool → Triple R → Triple R
  | [], P => P
  | bit::rest, P =>
    let dbl := doublePoint a P
    walk a base rest (if bit then addPoint dbl base else dbl)

def bitValue : List Bool → ℕ → ℕ
  | [], k => k
  | bit::rest, k => bitValue rest (2*k+(if bit then 1 else 0))

def rowCheck (n a x y : ℕ) (bits : List Bool) : Bool :=
  let P : Triple (ZMod n) := ⟨x,y,1⟩
  let T := walk (a : ZMod n) P bits P
  decide (Nat.gcd T.z.val n = 1 ∧ T.x = (x : ZMod n)*T.z ∧ T.y = -(y : ZMod n)*T.z)

end BinaryECPP


namespace BinaryECPP

variable {R S : Type*} [CommRing R] [CommRing S]

def Triple.map (f : R →+* S) (P : Triple R) : Triple S := ⟨f P.x, f P.y, f P.z⟩

theorem map_chord (f : R →+* S) (P Q : Triple R) (h d : R) :
    (chord P Q h d).map f = chord (P.map f) (Q.map f) (f h) (f d) := by
  simp [chord, Triple.map]

theorem map_double (f : R →+* S) (a : R) (P : Triple R) :
    (doublePoint a P).map f = doublePoint (f a) (P.map f) := by
  simp [doublePoint, chord, Triple.map, map_ofNat]

theorem map_add (f : R →+* S) (P Q : Triple R) :
    (addPoint P Q).map f = addPoint (P.map f) (Q.map f) := by
  simp [addPoint, chord, Triple.map]

theorem map_walk (f : R →+* S) (a : R) (B : Triple R) (bits : List Bool) (P : Triple R) :
    (walk a B bits P).map f = walk (f a) (B.map f) bits (P.map f) := by
  induction bits generalizing P with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp only [walk, Bool.false_eq_true, if_false, if_true, ih, map_double, map_add]

end BinaryECPP


namespace BinaryECPP

variable {F : Type*} [Field F] [DecidableEq F]

def shortCurve (a b : F) : WeierstrassCurve.Affine F := ⟨0,0,0,a,b⟩

/-- The displayed affine point is obtained by dividing both coordinates by z. -/
def Represents (W : WeierstrassCurve.Affine F) (P : Triple F) (U : W.Point) : Prop :=
  ∃ (x y : F) (h : W.Nonsingular x y), P.x = x*P.z ∧ P.y = y*P.z ∧ U = .some x y h

theorem chord_nz {P Q : Triple F} {h d : F} (nz : (chord P Q h d).z ≠ 0) :
    d ≠ 0 ∧ P.z ≠ 0 ∧ Q.z ≠ 0 := by
  constructor
  · rintro rfl; simp [chord] at nz
  constructor
  · intro hz; simp [chord, hz] at nz
  · intro hz; simp [chord, hz] at nz

theorem chord_coords {P Q : Triple F} {x y u h d l : F}
    (px : P.x = x*P.z) (py : P.y = y*P.z) (qx : Q.x = u*Q.z) (slope : h = l*d) :
    let V := chord P Q h d
    let rx := l^2-x-u
    V.x = rx*V.z ∧ V.y = (l*(x-rx)-y)*V.z := by
  dsimp [chord]
  rw [px, py, qx, slope]
  constructor <;> ring

theorem walk_nz {a : F} {P B : Triple F} (bits : List Bool) :
    (walk a B bits P).z ≠ 0 → P.z ≠ 0 := by
  induction bits generalizing P with
  | nil => exact id
  | cons bit rest ih =>
    cases bit with
    | false =>
      intro nz
      exact (chord_nz (ih (P := doublePoint a P) nz)).2.1
    | true =>
      intro nz
      have last := ih (P := addPoint (doublePoint a P) B) nz
      exact (chord_nz (chord_nz last).2.1).2.1

open WeierstrassCurve.Affine

theorem double_rep {a b : F} {P : Triple F} {U : (shortCurve a b).Point}
    (rep : Represents (shortCurve a b) P U) (nz : (doublePoint a P).z ≠ 0) :
    Represents (shortCurve a b) (doublePoint a P) (U+U) := by
  obtain ⟨x,y,h,px,py,rfl⟩ := rep
  obtain ⟨den,pz,_⟩ := chord_nz nz
  have dy : 2*y ≠ 0 := by
    intro zero
    apply den
    rw [py]
    linear_combination P.z^2 * zero
  have ne : y ≠ (shortCurve a b).negY x y := by
    simp only [negY, shortCurve, zero_mul, sub_zero]
    intro bad
    apply dy
    linear_combination bad
  let l := (shortCurve a b).slope x x y y
  have slope : l * (2*y) = 3*x^2+a := by
    dsimp only [l]
    rw [slope_of_Y_ne rfl ne]
    simp only [shortCurve, negY, mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    rw [← two_mul]
    exact div_mul_cancel₀ _ dy
  have slope' : 3*P.x*P.x+a*P.z*P.z = l*(2*P.y*P.z) := by
    rw [px,py]
    linear_combination -P.z^2 * slope
  obtain ⟨vx,vy⟩ := chord_coords (Q := P) px py px slope'
  rw [Point.add_self_of_Y_ne ne]
  refine ⟨_,_,_, ?_, ?_, rfl⟩
  · simpa [doublePoint, addX, shortCurve, l] using vx
  · simpa [doublePoint, addX, addY, negY, negAddY, shortCurve, l, sub_eq_add_neg,
      mul_add, add_mul, mul_neg, neg_mul, add_comm, add_left_comm, add_assoc] using vy

end BinaryECPP


namespace BinaryECPP

variable {F : Type*} [Field F] [DecidableEq F]

open WeierstrassCurve.Affine

theorem add_rep {a b : F} {P Q : Triple F} {U V : (shortCurve a b).Point}
    (ru : Represents (shortCurve a b) P U) (rv : Represents (shortCurve a b) Q V)
    (nz : (addPoint P Q).z ≠ 0) : Represents (shortCurve a b) (addPoint P Q) (U+V) := by
  obtain ⟨x,y,h,px,py,rfl⟩ := ru
  obtain ⟨u,v,g,qx,qy,rfl⟩ := rv
  obtain ⟨den,_,_⟩ := chord_nz nz
  have ne : x ≠ u := by
    rintro rfl
    apply den
    rw [qx, px]
    ring
  let l := (shortCurve a b).slope x u y v
  have slope : l * (x-u) = y-v := by
    dsimp only [l]
    rw [slope_of_X_ne ne, div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
  have slope' : P.y*Q.z-Q.y*P.z = l*(P.x*Q.z-Q.x*P.z) := by
    rw [px,py,qx,qy]
    linear_combination -(P.z*Q.z) * slope
  obtain ⟨vx,vy⟩ := chord_coords px py qx slope'
  rw [Point.add_of_X_ne ne]
  refine ⟨_,_,_, ?_, ?_, rfl⟩
  · simpa [addPoint, addX, shortCurve, l] using vx
  · simpa [addPoint, addX, addY, negY, negAddY, shortCurve, l, sub_eq_add_neg,
      mul_add, add_mul, mul_neg, neg_mul, add_comm, add_left_comm, add_assoc] using vy

theorem walk_rep {a b : F} {P B : Triple F} {T : (shortCurve a b).Point} {k : ℕ}
    (bits : List Bool) (base : Represents (shortCurve a b) B T)
    (start : Represents (shortCurve a b) P (k • T)) (nz : (walk a B bits P).z ≠ 0) :
    Represents (shortCurve a b) (walk a B bits P) (bitValue bits k • T) := by
  induction bits generalizing P k with
  | nil => exact start
  | cons bit rest ih =>
    cases bit with
    | false =>
      change Represents _ (walk a B rest (doublePoint a P)) (bitValue rest (2*k+0) • T)
      apply ih _ nz
      have dbl := double_rep start (walk_nz rest nz)
      simpa [two_mul, add_nsmul] using dbl
    | true =>
      change Represents _ (walk a B rest (addPoint (doublePoint a P) B)) (bitValue rest (2*k+1) • T)
      apply ih _ nz
      have z := walk_nz rest nz
      have dbl := double_rep start (chord_nz z).2.1
      simpa [two_mul, add_nsmul] using add_rep dbl base z

end BinaryECPP


namespace BinaryECPP

def reduceTriple (n : ℕ) (P : Triple ℤ) : Triple ℤ := ⟨P.x % n, P.y % n, P.z % n⟩

def intWalk (n : ℕ) (a : ℤ) (B : Triple ℤ) : List Bool → Triple ℤ → Triple ℤ
  | [], P => P
  | bit::rest, P =>
    let dbl := reduceTriple n (doublePoint a P)
    intWalk n a B rest (if bit then reduceTriple n (addPoint dbl B) else dbl)

theorem cast_reduce (n : ℕ) (P : Triple ℤ) :
    (reduceTriple n P).map (Int.castRingHom (ZMod n)) = P.map (Int.castRingHom (ZMod n)) := by
  simp [reduceTriple, Triple.map, ZMod.intCast_mod]

theorem cast_intWalk (n : ℕ) (a : ℤ) (B : Triple ℤ) (bits : List Bool) (P : Triple ℤ) :
    (intWalk n a B bits P).map (Int.castRingHom (ZMod n)) =
      walk (a : ZMod n) (B.map (Int.castRingHom (ZMod n))) bits (P.map (Int.castRingHom (ZMod n))) := by
  induction bits generalizing P with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp only [walk, intWalk, Bool.false_eq_true, if_false, if_true, ih,
      cast_reduce, map_add, map_double] <;> rfl

structure Chunk where
  bits : List Bool
  result : Triple ℤ

def checkChunks (n : ℕ) (a : ℤ) (B : Triple ℤ) : List Chunk → Triple ℤ → Bool
  | [], _ => true
  | c::cs, P => decide (intWalk n a B c.bits P = c.result) && checkChunks n a B cs c.result

def endpoint : List Chunk → Triple ℤ → Triple ℤ
  | [], P => P
  | c::cs, _ => endpoint cs c.result

theorem intWalk_append (n : ℕ) (a : ℤ) (B P : Triple ℤ) (u v : List Bool) :
    intWalk n a B (u ++ v) P = intWalk n a B v (intWalk n a B u P) := by
  induction u generalizing P with
  | nil => rfl
  | cons bit tail ih => exact ih _

theorem chunks_correct {n : ℕ} {a : ℤ} {B P : Triple ℤ} (cs : List Chunk)
    (ok : checkChunks n a B cs P = true) :
    intWalk n a B (cs.flatMap Chunk.bits) P = endpoint cs P := by
  induction cs generalizing P with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨value,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.flatMap_cons, intWalk_append, of_decide_eq_true value]
    exact ih rest

def bitsFrom : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, v => v.testBit k :: bitsFrom k v

def arithmeticRow (n q a x y : ℕ) (cs : List Chunk) : Bool :=
  let P : Triple ℤ := ⟨x,y,1⟩
  let T := endpoint cs P
  checkChunks n a P cs P &&
    decide (1 < n ∧ 2 * Nat.sqrt n + 1 < q ∧ bitValue (cs.flatMap Chunk.bits) 1 + 1 = q ∧
      Nat.gcd (2*y) n = 1 ∧ Int.gcd T.z n = 1 ∧
      (T.x - x*T.z) % n = 0 ∧ (T.y + y*T.z) % n = 0)

end BinaryECPP


namespace BinaryECPP

theorem cast_mod_at {n p : ℕ} [Fact p.Prime] (d : p ∣ n) (t : ℤ) :
    ((t % n : ℤ) : ZMod p) = (t : ZMod p) := by
  have eq := congrArg (ZMod.castHom d (ZMod p)) (ZMod.intCast_mod t n)
  simpa only [map_intCast] using eq

theorem cast_walk_at {n p : ℕ} [Fact p.Prime] (d : p ∣ n)
    (a : ℤ) (B : Triple ℤ) (bs : List Bool) (P : Triple ℤ) :
    (intWalk n a B bs P).map (Int.castRingHom (ZMod p)) =
      walk (a : ZMod p) (B.map (Int.castRingHom (ZMod p))) bs (P.map (Int.castRingHom (ZMod p))) := by
  have norm (U : Triple ℤ) :
      (reduceTriple n U).map (Int.castRingHom (ZMod p)) = U.map (Int.castRingHom (ZMod p)) := by
    simp [reduceTriple, Triple.map, cast_mod_at d]
  induction bs generalizing P with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp only [intWalk, walk, Bool.false_eq_true, if_false, if_true, ih,
      norm, map_double, map_add] <;> rfl

theorem int_unit_at {p n : ℕ} [hp : Fact p.Prime] (d : p ∣ n) {z : ℤ}
    (unit : Int.gcd z n = 1) : (z : ZMod p) ≠ 0 := by
  intro zero
  have dz := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp zero)
  have dg := Nat.dvd_gcd dz d
  have one : Nat.gcd z.natAbs n = 1 := unit
  exact hp.out.not_dvd_one (one ▸ dg)

theorem cast_zero_at {n p : ℕ} [Fact p.Prime] (d : p ∣ n) {t : ℤ}
    (h : t % n = 0) : (t : ZMod p) = 0 := by
  rw [← cast_mod_at d t, h, Int.cast_zero]

open WeierstrassCurve.Affine

theorem row_prime {n q a x y : ℕ} (cs : List Chunk) (hq : q.Prime)
    (checked : arithmeticRow n q a x y cs = true) : n.Prime := by
  let B : Triple ℤ := ⟨x,y,1⟩
  let E := endpoint cs B
  let bs := cs.flatMap Chunk.bits
  obtain ⟨run,numbers⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hn,large,bits,uy,uz,xe,ye⟩ := of_decide_eq_true numbers
  apply prime_of_curve_witnesses hn hq large
  intro p hp d
  let f := Int.castRingHom (ZMod p)
  let X : ZMod p := x
  let Y : ZMod p := y
  let A : ZMod p := a
  let b := Y^2-X^3-A*X
  let W := shortCurve A b
  have dy : 2*Y ≠ 0 := by
    have g : Int.gcd ((2:ℤ)*y) n = 1 := by exact_mod_cast uy
    simpa [Y] using (int_unit_at d g)
  have H : W.Nonsingular X Y := by
    apply (W.nonsingular_iff X Y).mpr
    constructor
    · apply (W.equation_iff X Y).mpr
      dsimp [W, shortCurve, b]; ring
    · right
      simp only [W, shortCurve, zero_mul, sub_zero]
      intro bad
      apply dy
      linear_combination bad
  let T : W.Point := .some X Y H
  refine ⟨W, rfl, rfl, T, by intro bad; contradiction, ?_⟩
  have base : Represents W (B.map f) T :=
    ⟨X,Y,H,by simp [B,f,Triple.map,X],by simp [B,f,Triple.map,Y],rfl⟩
  have endEq : walk A (B.map f) bs (B.map f) = E.map f := by
    simpa only [A, Int.cast_natCast] using ((cast_walk_at d (a : ℤ) B bs B).symm.trans (congrArg (Triple.map f) (chunks_correct cs run)))
  have nz : (E.z : ZMod p) ≠ 0 := int_unit_at d uz
  have repr := walk_rep bs base (k := 1) (by simpa only [one_nsmul] using base)
    (by rw [endEq]; exact nz)
  rw [endEq] at repr
  obtain ⟨u,v,Huv,ux,vy,pt⟩ := repr
  have ex : (E.x : ZMod p) = X*(E.z : ZMod p) := by
    have h := cast_zero_at d xe
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero] using h
  have ey : (E.y : ZMod p) = -Y*(E.z : ZMod p) := by
    have h := cast_zero_at d ye
    push_cast at h
    change (E.y : ZMod p) + Y * (E.z : ZMod p) = 0 at h
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h
  have ueq : u = X := mul_right_cancel₀ nz (ux.symm.trans ex)
  have veq : v = -Y := mul_right_cancel₀ nz (vy.symm.trans ey)
  rw [← bits, add_nsmul, one_nsmul, pt]
  apply Point.add_of_Y_eq ueq
  simpa [W, shortCurve, negY] using veq

end BinaryECPP


namespace BinarySource



set_option maxRecDepth 8192 in
theorem terminalPrime_14813 : Nat.Prime 14813 := by
  apply lucas_checked 14 2 [2, 2, 7, 23, 23] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem terminalPrime_36457 : Nat.Prime 36457 := by
  apply lucas_checked 16 5 [2, 2, 2, 3, 7, 7, 31] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem terminalPrime_1558343 : Nat.Prime 1558343 := by
  apply lucas_checked 21 5 [2, 19, 23, 1783] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | norm_num

set_option maxRecDepth 8192 in
theorem terminalPrime_31907203 : Nat.Prime 31907203 := by
  apply lucas_checked 25 2 [2, 3, 359, 14813] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact terminalPrime_14813
    | norm_num

set_option maxRecDepth 8192 in
theorem terminalPrime_12927815275603541 : Nat.Prime 12927815275603541 := by
  apply lucas_checked 54 2 [2, 2, 5, 13, 1558343, 31907203] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact terminalPrime_1558343
    | exact terminalPrime_31907203
    | norm_num

set_option maxRecDepth 8192 in
theorem terminalPrime_152704233126867767332789 : Nat.Prime 152704233126867767332789 := by
  apply lucas_checked 78 2 [2, 2, 3, 3, 3, 3, 36457, 12927815275603541] (by decide) (by decide) (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact terminalPrime_36457
    | exact terminalPrime_12927815275603541
    | norm_num

end BinarySource


namespace BinaryECPP



def chunks0 : List Chunk := [
  ⟨bitsFrom 44 14188790710296, ⟨5892992678068910802449833781855819803172332163975918641780440558053471530937240676484477991306232880387655498487387963988518007588459515901377775908672335319758968410998283401800522322561529580605011966687817636245363731891588791340893955317065930356310405194495369, 4416090368176688758632087107787885917893268874065721109146819921192483741882301006937068815143824576479587106646419676963529435248403561329303234917067326674630475173618654054586683032194734062757736554305470846671002412894400910413559954609198687131296620260368051, 15496038434397749690616309706158643203042753114265974114294678765054210404947141213333072686214468698580582699410923609258094049425229587516184659778007838802417735230140528717027659202141058090499357408844227355839254648244316598247554662253398824616311214206533677⟩⟩,
  ⟨bitsFrom 44 501494149389, ⟨13649126549128620428563106429727404787628742819674734789172201845556530669140974891481437560901260851818158558243659126995335280675349078425024020952288997025529928457127932435469145582140856332868086969176110630066984659033134121818414815402091833780686005312975591, 2664946025765143386494104958585669151855072732189673625879577350073540745403788940926268283569428834113652241870224998053507154557532393390773376818595082693892127862808357644864830157711739682370562316321876815256567479339776653557230266381446403734304564963724006, 3769920428126991598628809675836042644733176924943467761231322846950793756782628377132342880383359631105016309197700884868178278874884816541014226270537872667693384102862332641256739595582109518277288558081288974696637839150746639669423438749228929541710004632105367⟩⟩,
  ⟨bitsFrom 44 2300071340623, ⟨3083026936682501515057287789368053515858455561885801754599320910893050231960409956754845978994164547603910335594706978156398599550147418116507964623355375793143099362691221317990962210293287486083314363887643000078524039439660940660937946645877391023133114530398326, 1874198108544056377826486445945660294212252173593840471134113641418212895542458193292093509280457770946979150343912534478262978479822452081148924783430479918583403768119975893143699122163314152350015502898703057626944953831361832296506174088733142410736009887483992, 4012368144580952868847013116870662697756751791781182098859259563839956950940209671839398844084710730945998517761031156397797653291705406060706041365228450437843710600640331202856223198748851292682948469759464665285627310775683541187965258659600546832163557574453356⟩⟩,
  ⟨bitsFrom 44 1726452115941, ⟨14602290032850154045153184337527852966270249355753369821793709196279050702234412994958388496517235214634315154692488363004379620316369657001732229421560572089146240099868997897052747981712325254750550700099045327577736363200391598504481789534260294461773232863739313, 12203480648059612383273163840409470776891749700445731481497968544142680602183647927262408173552611274019750858993213206675231545720299578919852707243187864357726040655786706343400557137488187446245038393667808051608836687328863896446753852644913971508176712532420554, 4493026197819473595659679160433105326558939673946141258386107359558868127139239962725477931625404702894440179510331977064508008183170651151673962227370200425298352710942160120451067166237340069692607036762892779193862865449696115205933973637222572143732410221855459⟩⟩,
  ⟨bitsFrom 44 16203300717460, ⟨6956547516711286191281350616377286112389243158324152003808846033289299073991301771754566807456665599391299743001120631586693747723401074027449887212423840301093486510610746247129539538058858924459227211724895246734192513837611273724094306095120778948613907680950944, 13768637536526922069157359864960075221264174892871165359026962178817350317847688617944060379226066209264698687866358591273242977040446424841995837472480722677103489159533341211888223035763442623438414883412982739179097767983912678564173408647450984943808775625424783, 8591840545172252229202525698924807046928124831009245231677292557947947041934763199541533325441517974858194608596560522363835630310764628439898189456096842299963670271503492000517823275434780062917747980587252193087481783705593650967266021451832289132959202925488224⟩⟩,
  ⟨bitsFrom 44 1686569024132, ⟨1687875457129865054181239380151914687346139193341841534766305699278436910450762191698856218149179490357541305847936738341672637045956644864381393436072552879119224103507947318553081495092560749758204413051722967742327594730776128374211597599994946801737365410990510, 12863858969056667030388840379188005930232683045497302345914957855661499893972145731000753658504822580669725900006126195886654744621509896285194774707444818555880835527633893095104907986728928453841714546533563429780363110112710633471863992270075789295522297246851779, 10998730859107141411796152081479863372172688185104452453038656861682566814929834692646535210799767510558868182298521104198140268148674970891663693901294006345070048768055839969635610285823211999050651759136555605496287505764111263853579352495768263208610514461518117⟩⟩,
  ⟨bitsFrom 44 1319175393880, ⟨10396846737256206185958980313920051199396643512658838572723904293649169276383456444845402292688422686100326649242794537316438989353043978072683533237872373402345161607854643933052257268027820248350849991265435007233401503193704673589879170337042805342223713327731753, 6938220629840497724774830819264293457168765229490717058995087964841034391690271464390860108666778223848255423486419939989526951937572265616402687719767251752411443332664728483622872248638535518434765827153797983131641014534332535723593778613467837476866296483301310, 15384009891534220546369438793419088240580730754599901940604899426190370801965926642289098388376760016390207517149898415545045029163746808396802025569745615941829884159239398842448462477250824475362411469208159801692287517983532614647066677423321524307523110936651008⟩⟩,
  ⟨bitsFrom 44 2869566770173, ⟨9603045323406275040319030193632541750899749083674818983425519089108484711383987067046991088613801099687798959927700274535682981035174857875716340053487545770876740865816151369909833285309036199225798723901258391536291551751844313665323679289945912500448889898608581, 7670703960031636344861977150407131782902476355307254596662485489348285442426621174705438915224304856508523111201500199231935640718266829182648754863636350020461287001788123100956030729457153380129061359885526294128121434324085385671400996975505900611690763897464474, 885063570135122772524610382271110766612857346486513941216760904117070938872362729541265000997323025842761003522614492508862936283100499323402639300590116052771416875972135674070322059674081177979301283814471408859457795425405358012551245837875832380507964041474994⟩⟩,
  ⟨bitsFrom 44 17271938305970, ⟨16167598212202856412816647706490029415893202720700721319753818560713342140879531182356805223219033110717018204032249655657059835366855640569256098149561209328981764453531164093057850173922315960477595593873435627112447546413445188231108708638378082830295739391224620, 11456218476245928964229943389497464817240900705049010031862945548940712828691755177716273875430978132859224357504115553507864535096103739720796129523094444587223846422465386827001019173226751763952031356232954242891337156485111479344620637529058243580377136671207536, 1785161873247640140209629941103826787971531368629670141307642108716089125025469020710799240664433290554627806998356537172745507060734663756146750778036581380341363324488913609433455082950910746835493010518709869439111140825126805048200489597143042505944208428052503⟩⟩,
  ⟨bitsFrom 44 9819038537518, ⟨5801974750536632455002049114164313829259537283929846250204259682809607163391850921602423069849068536612222235087206944079938415394276252508932962821217570381472912539785333901253831385566581034315899800292989553412384496364066041875082560469585974702973186742293102, 14310357129465587414718655728249033241067236051168261225971369797227033686604003168464806579585913101112784109648246219900317437184694365491275983935908856434078714504971949982388636444710826691294230300039600443386351215417530544178794736295313174865218927132162548, 13817535050104031774438077339812096067684569378682466913688496936230668496609585312477707263852853954619595917043020095770110842281518515552315978709857591344724258773087023431204210350306621935340101887894524463686491861068346267546205596916402180896250692519492921⟩⟩,
  ⟨bitsFrom 44 13185133632390, ⟨273762565141907510361438587647474346488213602496526085324596617944808595922984334215173158713190763162501910682259796469421882535880949873587518594046480856524656146116005067451275029020040973265222496122205518170097701864378144856411515366010131453584153131333722, 9007457461101184274494769344662217813984369030849323224676744555940094451029137073913080728429002354396498122781186885271623318133535130668502666410557939051909046269954590044109819257522436437704815442275487295309963575140258286272351960163149166035401096758441230, 16923741484986787682611238174116811786088572760235902353485277547445019651413896666223680917887360542992200178078160854029135064013600089923940327890565811900477706371417182504955494404183239726831320441571850924458786316500644060794251442566606300711875675735057165⟩⟩,
  ⟨bitsFrom 44 11526776576269, ⟨2209872972163163610303749533713943010319333732965713183608279641973625126469467781638289859299223940846165389312299120811253709730563518378762825164794881922352432132913807735070996857634933537750505060079534802358440299373936790894727554156672743477609231360528330, 17403849244138459335009091867298064169822294902600948196496904400567535583147623964542944253437387379892228436320996148913715609181543235436031304954830257315330387450927730201527892502270235513546102440112634640471664084042194287167186130311420059827409525615286461, 5483697199415937916703421266974141301080825158143693139723819303853784211097510630962473762607413718312685565170417026263952956239315716386504640478541229684737013022872408032642953382435177414010975321843107729030016414234613955460989975725272893189056039995616393⟩⟩,
  ⟨bitsFrom 44 13828239637967, ⟨1801249960752334929144161876118826207067188645377635141748643854090199616534435779644189908012622704094152985268758829539493249276164717192935984869834798466676275841177339611671082761422045640674334388320451330849777804745421918758051639844820371526888661684889417, 9558076375996937511759842628284221965962065687439398110531321347437110936894492714179345050124598821476077851489597126797918904029134671049944474683434561326821707093356342045287089901659404442318963508123464083976275863371664392161225893656477949221960806675882812, 12518943476310507434431478060847806469259291400489694532188902164261921389782349684416797591114684656028667902566198062768787176636629610670839686575074198550808847735220425302681638365658614425361719976623740828249958707508962119572905313324770694787802512657029216⟩⟩,
  ⟨bitsFrom 44 33435045980, ⟨16007925863539602828040226686030062458650526290426310625674529183140007106827402507124441768370472959425608981162324782752041117780347067950845667632340557063159521476400844853197975160222173319996246240714076384792660243150708190977212531488215911591466432953284146, 1301913404055174199716004327905732728963869564667164120751776601990523698057658197059649233255403212085916404556551499868964949822540812158649875067639710301356815050647891255283326819999803641240014035664957731506217948117628021980905038420201922530679701873247299, 4759879777393162287871504330894222747187172748774559850029534895807290308959132072476916262846725589772813060060008189777134412283330333384244963172561703112418730710411014241782876472798599811874102027269475481207478762824689614236940592032730178893990993984047305⟩⟩,
  ⟨bitsFrom 44 1849637069512, ⟨9225082586384581837255743599607175548864067613613046876074911724485993859685463961872972012684998660370019377040010317038510520955039706343138639192638207259418777029894917810784952011861607100737908883067072728248745349552794586513625832103651515263259653456045887, 919009396350507865920667284154764874977938572376125425217652330173639765701813421899542907773650915607059421661833847189634339557513432524929295968295266925090222402365445895522814356607402162994296986256088346843413819127058317661340813383326294215642217230032218, 8910343772830495863601405373795480265323399691840863381511190154265831345897293376708432574126252682336671256413334438274403203727667326784458913452835755754839527050681498363758174608326140138504503988312717643815558316206342066219266541724869042620606948135127312⟩⟩,
  ⟨bitsFrom 44 11568204018959, ⟨1574641286177400388889573672884076637969284549220516253321710371474860121040548591187968328108994891691903186632326754793907799442639789677519876114836061804751908744465023450914167449818500815021217102686564702870053604309984296347217972503261080606304861268120178, 4584949034411861073677662211710456100627922406267105243846687590388221572792141294778575843652431057933645328122234990767035123023693842475253574494744834190274653940793480269720160954385801471674313719798482963797999177347388873498085856855296760260191157275613577, 7023262878216582521486693739045597687114228765241765289441562001182688646931586843292153011366253881413894780452226161965377830396273621127388409424308673481495563124159502390949683037819140347957857422235916988890902880673061076127708411493632360462027622458658942⟩⟩,
  ⟨bitsFrom 44 7408547591921, ⟨7285604143291935063818255301448683985643498876260511996382437536237838869519844624568973417819360700780818833314297120720146389419141189536348476702725445809613995910087943220623746965125499876918175973296632039717262419642593913515719111324161098668242281275651963, 4860431236301548719022426395909403058707797166383994784688572541521446630552145321525342904347542952110162866588792915038451343891508752870633522484229996348026451418963796147542966605142899976340845448206428275465508336142233643949691779789257638125982495336564347, 13883638345159945967864034102461462661349688239049687612425469016459752752069864032152324536566382479294594373485739221629099444504351768137269664979501823339463826984006919287177192136633239514093492850230383770745983820446116495741478918841819298949643253518867925⟩⟩,
  ⟨bitsFrom 44 14927379102028, ⟨13518665369548787609758634640097732461333372351375351052662440418947622256935754610124046403986728892466300448819369046392678547120309698973222683461995154379754484823326972771403489932996077109879305411710060796995963747754138059162672094181161500877378227749110284, 8783216681393421268735569079740702458738048242767137547269758001253501435892784520493277674789510104557554678836882004664633972376402163338585245530328042961244664000655370038587774536198151568443691336505765045408756747810658923714535751231579385480253997207784598, 15612781349873230404626112354409814290617557838722560029832060175440942410616623464771041057380103930351072569286020332985988328799866692168645763055516061334830394880078673526346201110088006985405018765668954400131226826634952543665132154006830759174139209044742476⟩⟩,
  ⟨bitsFrom 44 10573999197797, ⟨14948547238757749599867686423987149948949330810079996592908688665145040909682115962330113513852107670088520600277530235565832560647433518512776711193687972558974901825288407289674418414310539527918794470377008062431795983797850067632735416962834827298285739586309797, 8279810321242400242214834666395768554242713684288641566066912695644234305198491016314472211100923328723509497865089023663986815496354746667633477881487146637874853588076497935631564276590120171287403585753572549917785523258176237849256994324361839689536330481842572, 13269245204197461395861492427537282032401179534083124967012562470948921621974718591647826586405353895582763096774869839735322201896019874054532060457461272374070153541709715441058637306918886902994341306512385611116730820795511948908251520228504968023394254292181105⟩⟩,
  ⟨bitsFrom 24 3049150, ⟨11541375850863641648017392694974286516373268946422494517649723305093906177313070438367627487919196237102811171626466119852153592900976499190445691976090463696496847930565133046866876556574052387680350562271431024200534717146524569840501734911449945744566499370584547, 4460707597841161635439896249195207559163464833656019247819368902825237518055632159649041120585626086571630340829557763580136007219988981075731081428855389540896940934334584187956875498595522752321538624728057700210066027840184896980659926527050262330878126699906179, 15652032523797412344054262201841067671549429792247150043934743869921993678839780902762857801368749914017431754241438024401637806145664293763475290806426886124968143519306693626006040860425065381431468557259349169230005585931164895207813023067337785859239314555535242⟩⟩]
set_option maxRecDepth 16384 in
theorem arith0 : arithmeticRow 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313 13888127742210143572351385128747141943484054766056037496658592848043002636918369215750404398465248590582234496826384653146153363514084430002415062319117187563935541300377205792706800960845569382703209230327605803391645466195027110077183244023901025026188412607 17391830362423148436308937911045305858881657781301313473940347713166897782268924106727592394776596723217894991385904890556960676867186405734760747660749388932591094823315961463466028983433373554936221117644915214356104371363454988988351979921605299912815015240324246 9949508954225166308477615090622897086920073971548816460432149375255414775865375575843110946115316839386391692161671979492343338013730018913273889234665163951346412007466190173185024987616133530159211902165151183013302742094158742194711280749665795638781791192944633 16592242315972461467137963188757539971012425489932277724433590759074153717987367528873121392119292102605647840274438964789925152119579309990077776389548677036739398038503424943199624989220259909843980359926515724727334233810137037484324500074037758859789737279106627 chunks0 = true := by decide +kernel

def chunks1 : List Chunk := [
  ⟨bitsFrom 44 14266570878565, ⟨9504239911933332376296858869949241037881907938327099489674601491989609157490155063074655384997764867992753521049711556882724446243096792546517616399985001511985081325325587896262142309907783238010565378180322324939838216581018646116807273418851739623509695030, 1109075766172678704453663504695650731032083997421870064721581424707136265826749991494892255103800540826140587405166702607298995862496860880219471283750772551318283832022974942011847891319632745794600985856093690656398634952314552455277441813238625554681503298, 1770514233429825582914000386786824592804745896160615607210754870495050777992470484826146790664943978742960543942759292821293901399564073634241607180288914583801074282355768487132919400260011500802920729192558765628489385146970666689967593530799937788540401889⟩⟩,
  ⟨bitsFrom 44 442444794732, ⟨3246413949081202356318290824383786759997218016653589716747187226859282532130723575245716201742369628305466569092689267312776589385450492306207298352856624493113556298210696799835585231032898800559616340807672736121502492888777391719480546493522970885743996503, 4663385739200441104217340553698897430730879453734306649472656242295593950829763170096808227000793009524675518414080024446864847442826215269985209254117553432490501883391489506383370324269125099379989166557521231788255994527399852650294477808178639596336229355, 5878479486778360349445110469990048458989061292902836429290911938772113495518074611349302795439979673117744320927182735137673690151350745750135036713587427605677325374277220136111966518706812560258700394339619863528890735872979320478621810829132545702644966223⟩⟩,
  ⟨bitsFrom 44 4751212404410, ⟨4731172848613668888283664320101198300251044436939435521061697809552326083421457486418952388363531630956660741740944083978048694365299317302826552944244131610136430159511708261968290549442367664322691068274967432026610425820246868613290221506077602152454878626, 10717625582172836465523210987883254298492660801165366063692042272379176571809530344283173471676020329392800253580163392502676152454829604350374321203071643270121201695248520665550600699065609069428801862134097605140920802634622821680089992503675685151709864641, 669063563343057443821392336680066349178879852308208032578117900639716706234320034170965318360497294268341611432347095303620034544190727453600983274967225293510389973832126320273075780293789276565137073801788846490825430179935006565292617428098357071543815834⟩⟩,
  ⟨bitsFrom 44 5330057611363, ⟨8632899622016191214748704496007866792973065096166641515887027164133286638316527578516918535446870957260994922915299426781912070624187596520680614696214992773492744644168601010205646500357654385999552789401338378274625883675158301960653716739569893662713469817, 10546430013854214362672540168873798534013239745759376969740676813742158637479951840961988683760518278473902968751829539192797713187801490641227285820340604990911207187052327369149454283745503767015016309270327416799604541447617329493880927701528672854294553821, 878286914261667592658035185293431646385096450284505364243115412531500093891262422381073138268511222469779640697803387726642220194035900597214777309134361192255728094036074182830110591702315266586563923210927069698490841500121812437605507142905926276678953748⟩⟩,
  ⟨bitsFrom 44 2870139472530, ⟨6399549493422128670305966590099485036954644077398413593173425032658096608389354245738196353468336532290076010925819143731912104242567718823727801731020390286780999286483852582058055763667847653046142983452826988777586162019516016150757436835542117694741411954, 1889492203953784330936522540124064826306318511357091825981903046443735627410873298831077496101182417336723782769729504411351495238458902056110141668451548117073502190406337843841373822842172464825461371700021863766381987696705161306209955883784365111148264144, 9398827725275869586407094014823923880932118969172915595170891305287790452760044421771018023816072413019962922259479689134333520388720686493357945286580084953742105607336622896540231779453777906964875711925228941135007335311366827373633661375251518982907882919⟩⟩,
  ⟨bitsFrom 44 12385505838760, ⟨11928396931259633591275506385383981477029087692648242237282229613837222038882246834943932449440502795022368509345331388597842072930823294177775970354379514678883163390968957803200253339887938469570347086139465458929333470157333970531448617121380441966534465382, 7911530002902335734311854881843720129602711716581180406373014325593663811551159786343618072698376692480475031308389617161627713437692207558795129634920614403984048095296641895834696440643723986502674399674049253098284540726468108762085392747445650713255988993, 5749608199011948512520216580470803700039720867958383859319329987997531376697470765721217528556527424167364241611596878506199295545714307572679674724133594229302674021229847762429095908265334582086573716098442328608209992785764504412921520458647122154299852401⟩⟩,
  ⟨bitsFrom 44 4146797958509, ⟨4926465961247762694237993696392639882604401039193580233054815971534956790850660394146898635564489841718521079480529093773471280527511531691610479908377269289983910272276415263575336996365778331792462214896604632353422616397775295137420596475897762078018836596, 10739225493896822783650076200193853750194733568326867804603319644599028377947073624438408553792616447344378792161071945061193124970156488115847299560250241773550702241703552469468095614693798775925142383393358363531005234156189536290946702433788742260352147303, 2457983944537811208538979281690574174882255627651831897068964709426118086391056913854756190754223483117757831140323222929440583748566703124881058381090782799947828560464439967395568312018218872684374929632660070513165940550225588333745964085529627858221573852⟩⟩,
  ⟨bitsFrom 44 9773966601514, ⟨576895422203486287457455782699495754104388987172484585532037394969021327351374192917549704742223259644915947260976728101073108588368163095460938693105639791867991882076113038222170193449064834842388980517482278869578206617310777613827735814671448536071701734, 2853131581825409413033174844757850304730393594961426249516440971162928018517124950222627423896819445595929671453197916674579726812906095584276798708901442889224339185567511495624451525276450149207318568810972010086856478041671383513655086872487238182174271552, 6963263775214835660935713125578999788869547268162417913882446400643626819248847033775634535780691939612412761334321954021138469279012387862698134669768716631492955163109822934462332575800279813222189169894007839169086739085755140855912972878533953050666696654⟩⟩,
  ⟨bitsFrom 44 3691674659012, ⟨12294257962910416535346417818371765308297835936532970660708136999608367101316064842887768106778457731770216483276728762741908943934460092267914650402541110311434030749179911492683095738556637291256080958320954185761792301349601168860079911927709931215525645389, 11515477062588102319471716730055161875789139362127774023755909023830376819580855069856399544225480646998161258211905175823129262039621857166392589924962042420902645913286716981782941351123782826666831484771177405040931260294468709025399103451842003321013091498, 2875386493488249163184013475608006250787923919983956557824700383345130784066148604628947313894725125313550734879628896387965685773845629666783831841513106377732038478651933844133078605101791161086551414487905644991287726741841417506689765631986905213729662233⟩⟩,
  ⟨bitsFrom 44 646566925203, ⟨13649017917330338112384361403022368421819292416356133312688364622361742194591718513104330949379701536173239644085320667310301230740876138597077913902135539649973910205230240614592219798190890642420271265710612431447860284319026913205009517341383121741823180233, 13271662637668381928292661271796579654520133981129039497081120620436277730299736124681454856739869785516132810922161828060505572956813533457104463222861955625018934285447626812668678942347112521532511237575541537762968753450939170961544668905857078392811013651, 8680130644695062243233841263407494485803475916471681252871985495734244830586081316688916948883169979639191527732049347506239406923809097920817391906459184528742144949107170514836551916963445702008423588574031957376298157665772871264053052523428841665307986760⟩⟩,
  ⟨bitsFrom 44 11056209702732, ⟨12547617389246745170421679175515331257903538949939115998820590357333189410420558563090984949343418381554784727288988719649971211698987569330829585479536133846714936407592426658714894167491908993968095182776752543585567787847132129643262822054915824721526111363, 8883775479697520807762837375248677129018907713323535487557080497660526397234066935476899149398177010615119084911879365572808302739741052774435880990712025271805766464524697436206862451925681612505719390677898302011449914006450643524960636796526917521241454423, 4865041171981853169928119015239630990380567342243981145369050672102850478715180532682436416728139982676441990717691015924405138264075811255207969215626944474625649727751602965528122527836635217440914730251502826338031758280707923041077372639231339597918664774⟩⟩,
  ⟨bitsFrom 44 2005889884429, ⟨4086208134822080205570394124786469214631212329527151073662543310218934546640954296199230484575324908409598005475887268222074248509608876549507915182898177518512853610408729938118789817117974715660607201887943650986765958402193727671461585609284629795271919965, 5386015602326792781904845059917853885753843289235724228215218470430402593343009238983103447036204575906575927090563307623216910140602717491919918027870046618233006097432775275850678856909973392604677447857299607009205320748182281334175962819932413477603123972, 3640810185018621430492676462787311177028236887787448780808078513802660332067282180900891267563963075706038257163056768449614448301838362925928215397798614577327323363510738234511023047035838527240669837916248008547008786457197084323443197526344380781375249921⟩⟩,
  ⟨bitsFrom 44 12856331333633, ⟨2061788489267399538160375040165582143857873469960067313407744422954131892241661125071097597814483915305738709894805571274042946683078706972216722108243584951224128858119591139030427271820649902201999119928610168975826597728928159420709848459834087441872308612, 11906581991547523361250264142052298886136397107850423764324363678964445006052686787224969847672809912614859475544413905858769287125425742551149488820959850688025597161765362009766590181374892532979493116278231325701613121766639003727394673732924000840261192563, 8458488185747767468631766597309104390372872933831333480665143499464044387035927631038342997258989754881465443261828191863545198398485024583182252309547312329022010684078828005090356396267866569967623693302064565704216766175058251883726248335307201297429837818⟩⟩,
  ⟨bitsFrom 44 16834873200348, ⟨12390441859593373027435397483789032603950718802355110765811963122342234071371448586826719047123670676389170660310175160105989717819486058348508122778920370074928173437974968531867283838874222769408402592843153382154750159525642645659074787268256901411896628296, 7365122662738385752838920935303090501249804465930551659536049890119924531997616113791958715613990171368231602320113827049687001634684768693508734691735572774981669597199918491037678623873031577943750258531947604322731449677472595542627403538624103237017620621, 153706013964806683229325496085388662155573558382316593806807952765672789536224582055028509267806090240758985134651666293888371776391071973028539209266850465905356542674203426914532095003422568965835498060475362915319240696175279443413740945229869944772505344⟩⟩,
  ⟨bitsFrom 44 16830117800463, ⟨9026087802318853117350007320150913304130738552655346228304120940567685795471549911629972523749017769819817722824105345077212967057141231971785878644085443488625935835295083392913273668174471243312524487679899737989443442858688378646052768225977263460040408845, 6316001107367836555509216874344008599489353537941365392907812114041821689372373497094253776982209859658117544809873090786274336349747374753229204725958778142620543522570830280569108804914365108453011416952682134724533628566478006105232387271339729913536812618, 11707921063463051970606643267647722231620508984428135217597374464848995066511601780827746715660110533574388113687640591727030758521523496297450518466257799640927507922624548248015688228063915241104402149243970597647708660814921124958071875420439716967955363330⟩⟩,
  ⟨bitsFrom 44 15239065470863, ⟨12233099532263269904131912575992253714815782515349139528071143258978580576219697245659852493791123867799287896813387289852096665999774330485488975412794690477042416644841547239090303321516024967341599834172315689025655361185113959553369548932050726609637057020, 2880568636766677962354891234397972281266984803918068793277443858280996295076727112565305870863645477474082315280216652244678943274263179106911931232577146116183301134981570673504176003676898303843398625840518049853357486883614940023374792235991215530255588478, 7683524005659494131698477507980705079317222147115831631301364846412929821072519210548391418797204806954785504941327741291018726938281698173863879627985095203520730586258769727770231229740812568238020402631836564236176582492329531537516774219704694769921648294⟩⟩,
  ⟨bitsFrom 44 6663805082265, ⟨5013532953725151874187140981445038293878548555497196482803287464638666854537964585039328928754860767346420416805047727793493676013135768904779164192183217265664167194114788755590867172629142052485197602386484946256444159038937802537625545312843312922276760084, 9925565961645541104988399143407956512790150321328000559016471684998863965169461484421093378494745435684695155987264814275208795820220116124096413311722373660735026283005958117025462026380628448835326790399903309631443759333206238825225830098987565614965002353, 9960090328181810226481656469743867799103722903588210889676101537645478480772778699512605504339364875933459921610083527955029675906146990220942000957683223139736077520143992110127142327925220853917814871952410600580096931838705658453873488230506216879278267809⟩⟩,
  ⟨bitsFrom 44 10312209689972, ⟨1758016599248694578252487320467263267750457381347620560174512009922122019121438183090898733309590890738492533278476949825706478585480366869560522193116404720502282650966847226181602964250719683746114559943557128690562202334645421913821067965943533055939832002, 10651194683733950366792153910852805358510470816072370107950673247077172696381037042991392085199903406230762261862619173755426430501207765556266190747291328834794611768749270331680444996963159926035596211882650252276763749371574930514345250270309922217098422014, 2828478850580387563073237246239670610851156460142460237394438043548701404686445668696674006321633276103863854136694085960964762812818305252347221620483437188240200500659058700285938742341328559822665351500702753176909501647457069584619235067485905987088453590⟩⟩,
  ⟨bitsFrom 44 14190345819587, ⟨8065820002949038902331031771998236067048412570451056700637485269953276938497534503060085854350170632835492253936733827216900062663707215547846278095654067176818444477602183204752493156437936331921756127338318820682216122887265060144002133200024444098702442720, 11361309693674308633903578024200946543438771206221813674105259755114663150982202856173662314101288678732766723310841463032561913162813350499133133286603503556624630298256106522684884016407419104781459384813865057068148559764765604161573618206329401495697710229, 11198168269032536046294274350420249138550485407837210160051980377448541520207686322041712515382161829000547678660818002371882906850429066349260608771419809674635910638801693429654858221965747370443324154386868132725302323807119462605217724724695932272728484160⟩⟩,
  ⟨bitsFrom 13 6798, ⟨6962233230305733669997341409052593809044676220802827930978998623221186853989746013622260430416934119640483167470620847452071245604291068255161172451987144740579729857755220102581069279026786217922919920054671914652623246528505775363655419115137693785591954776, 11917450461508837640716449050224117695407144163250668644715358000854819545548830050618260754119004144596871161235488440544699669629370896086031440817147950107607647886946550750277529682506941615447505309366615041589752895504305308312946014877180195638578994801, 3787991917666034849752868507186857554248727706395752802917988481751375194729218176391136843569797016431561182592488245766902147194779322361888074925911105113765294186597541785078450036312322177777664727334162800871638204241071674936243193697481994022841440610⟩⟩]
set_option maxRecDepth 16384 in
theorem arith1 : arithmeticRow 13888127742210143572351385128747141943484054766056037496658592848043002636918369215750404398465248590582234496826384653146153363514084430002415062319117187563935541300377205792706800960845569382703209230327605803391645466195027110077183244023901025026188412607 6797908831233550451469106768843437074637324897726890600420260816467451119392251206926287028127874983153320850135283726454309037451044161969257242474165850734089450908460819476017198797619297286139746153600082316337783590732130178127610119731057759662668431 645903283116975069805970261564336070574967691402602781991468802300567093685048959760809663463894629319158690954762116532998302247829432317295697670007216126947252566757856253329436943949602809817803158417983005217634315267990755519609925487947833383045489862 10483377926973394688552181408221775424088729189193866624518066748918476947332751631802842006884963856628805412246305049286407130233025711487775571785071910127005107615708332350534565682098518330723094067719788165766477791346255095604697570213661269175588893440 5697145817051237418910889968961487941507930257293136840832377835251037218288155393751778962471715928385100831728707601453921348978545432687862401902142748836493196063904155184164736596534200205503536549495872132012933938504091232503242388613198475064508006304 chunks1 = true := by decide +kernel

def chunks2 : List Chunk := [
  ⟨bitsFrom 44 2480644036576, ⟨3567814236852313945406299576958310912213371980465282712421822840600977014665347638706947325019867719764600784883023419659274352332984937137889254228420090504975224671184884889302362767365025698966602692665552734066477534570164588880350684767025333323851615, 5346401010530485164344720484277261815030195908776609383100488258326415221852021892537473983824785776197124751684854407935390616385144231111143268275648392892920444316550387080544400865010047131971469781309601707631638032423423664128922688871938816837748206, 5782213152233413551306440930218901967204174706752693197542502997903544482488004608099418157352533067487443736138706026678966142923859678497420102113535065997892501670374233677411980123671881933453909669084193862819451594892902439183345673212937729364412463⟩⟩,
  ⟨bitsFrom 44 3482756830612, ⟨2546173749760023102786949577011480055302640611877890712681634258220564573665868720076629302123705541327001506228655848402369077944051271406046620454361450882998799372921740547736867764642500277625893710389911027889547054076549352200069885588929925949846254, 2922267086276127323103361849817747825138944475833337582676548303381840220135101284944669900299098210248232485549305497898229563142048633749229504841797293398042380971749726978733851209698461686978781837117464473864134588026904752321045931132711621103206, 669278982643749848103707338291647496922188922307162894080246226119461398608280490585042577147214619660895745742144922276144596162992998390165931155254753972060939127506969253449855440187981475919862011131351910428629420625020643724054854290413115364242686⟩⟩,
  ⟨bitsFrom 44 8957720973751, ⟨4568780420717522691331483897271271807999851796031303915332112546670904264999258309390564146553753595040036996548037362395393229740865512196966492289503016556652619989161953082224421181439142403270899599085819090072819537546651065929668364961780640487432896, 1225832172584201435858199127150571968917028856192379770549442947202676801996380596556252978231456506799424700373409672728506917866045968538072513339468802760111966856858239516860666006317781516846086620824363686294022522810003873292830681196644265857465605, 6793609939502505032602505359405368101711659127895088069626880636528412635817997923278651955545232819038282845695428332178435350852609011664122990018142976697868511325323697555425322846251774962222999892885226161232594555770627364785848826592064757394533370⟩⟩,
  ⟨bitsFrom 44 5991249499670, ⟨3254015412949962523912209798402263335896958096671626344357445484227071440686495775588832366066444093966127862685498138044126448999204781435422841215907559816228525904614314246350168609766755592478671339508502062131851902390165986443263591275211917009734311, 2677570793731512403809710467062736239513749947479585397160268599312643912500336397510657711949285099030810861258548142034422097919205648401612454146682765209356128308252282711312551132388454620717826364666818502497780697967588022949473280275818224048275708, 5603073007561797866332646751842173057050045303738414203579089367995822033192598017542982217278279717975163102966450433299159639264129553903108694324630715364782190325838467775444136567494332783772758895480934639617608987737332714554960193177561232156919719⟩⟩,
  ⟨bitsFrom 44 15192592440419, ⟨2950117238744628502949213281378560174421021139563618500701633935996112045647851471867568380713945002272317532992588784748131329464245388628988459205163819733205483751120888187663436943519234996837977649880310739469688539772428103257402072588775254584088394, 1006394535534780468043309807294970003011301818113004685411976653240725416530967538775284012991173144601191960197785537224306310514657527124751389927263954560766363169810440052526583017379239149017092506968934544380270620771213863734142721115158250743237753, 3785716963803047636689926480564011544824537494485742927353392174289402591048748224252471474928852213970383655314210593434566235410842052842103214814772342861930656419767133406480069303606923272946745556406855105572602218312836160646294728063180233140296545⟩⟩,
  ⟨bitsFrom 44 9148492290360, ⟨5854442687685418229032725312117787984678767099478420246228934531398563485817245472303488734791488977739634804982762348679462045385604267871707635577507531931331609399503418573807947929198662959096741019823732939865986419408791228877842334501470410433342717, 3948291136315668304550228395681108385994542193715198737417546493571606362958067559743432936393708882320312129549719076956491428190341481846668793290002104142669430715131447696531659962321016286983021177733063570679309866915224728226626708221007176100895652, 6646862858989469602054467654100562239433509250017276319205647789392518051617317242514825930213705463832768546150637497644574597377940616057860283800293656999695356328992127879947083871914519185886910261123916650748386725351161190118548763440111069227198070⟩⟩,
  ⟨bitsFrom 44 17095625926437, ⟨1581529374440319625338863602960465316042042742717895281458886593754415948496360646747330422256777404474390906530150031759755346087881222102197907289087042535842421598542764328600098032529319545683329973425174372815639207415527855267972154574201216212234168, 1928007355729111935030993197297740138642659974087520341809128627746054698528985205244839427528775233137489977767569522646324141794293642592131730111105236179471673123990028086226594069358053351118913163817292043513236102484720962578146436708325132794394121, 1042945764828493491911457593176179080289067784619745709065863034801681415241452194397256610863323706492752185928289517712016621264652390083471698852486380733775537406284061528911005098642962321092713124259735877083268880694276626602567107114497336469736865⟩⟩,
  ⟨bitsFrom 44 7129635746769, ⟨5223868407400315011312372990932416332278646044303473670078853425766334898498119196997595287784158867817236263681003358585417991965994220110768804928758865939786809247541311915393474260875484825678249951173490551520439722618906227649953809288973356619103530, 3589749575295081829662683289681813623475006434787567494821765391542783813956567730296804182004167936897316227564786136736779197448873013599383381881901843215891863817281350050931874412305075478831386527399656948090234320071583325508327850943212728703426324, 1404448958765998203576519959817423537906903131076143733993463971874413440164273831800354206601630483226549442103996321267400486103254791264971303599038034290158481795856395615622902877343285415667568934158522166574491025892235539825744071516271330308731174⟩⟩,
  ⟨bitsFrom 44 6165883925602, ⟨2261035703416994166533597409284209691231531926523493550262597695064734637736294240185335656611502457607229604142918309603714742900714811658615666557212264515406796058488612469082696446154870200149892103301078786993796179110995822630631875648972856451194834, 1593522232235024483069068667631551226401465387950064817211212730740118221008079947992099648409046755025754904223269723925876735882096185568253915941217972840717943766285544219459850136131195085836020587967643373054257973712528155179603609844611095023057344, 5504269188186584161319477332489344209336583362892700259838337406905128666286522267152327636722077406728631153772491141374481074576947598848262226612441466825934743306739578944925224483951930974329875184068905316358938665358257810149472335223881278220115783⟩⟩,
  ⟨bitsFrom 44 2718361048923, ⟨1631938964483560279426328537925567276417198215356501818311581152857756547280781380369918690672799182644096693105120249700155807493159699015400453377161302368621653978273994958502610662718002712585632465466557683721918714984896743042051072240441273766554216, 3428083679262367686834018457551423164527362006513644976643749805117390417887889533738334404580654725102595698131767713596294616379223289816883380202501303198591392235490020142983198473299586309065111153274692565411025081600513319095078179241223380270490167, 5114284714530625320025099239518103537107066017215099164434342482094126628470541328980250023330749588605305154096018977634019215575658372041157330298510142975197092845868420137822315531060420556721050949801254535190122110728917729218729269032655224557344843⟩⟩,
  ⟨bitsFrom 44 10283326027152, ⟨4806200793832572128567332768179823198897521625797018595897163588873612073883741425527599810089499066182781694585837813565726903069225506355657843262805768759568084318397454200769795276123538005917099795058463678045457660636600264209907052348073360475140933, 3271369927899296450826648835651788512691918319734918035672984552475119662422892797961267913207760521710855877724518718394590647394836960577836695517129574663055852368918745596427220903258475112157581193737147729879206415467292797972695562660984843193580540, 5319780496699094088119791665767112844500684932910284725424042782106175452519977896883725480440862378956479469775610625349268063043135616534293053333075481487360156495415448672270737159945121289361191185849436649497633158590595632831009986633196626805685399⟩⟩,
  ⟨bitsFrom 44 1053184109508, ⟨5531773860316010100671715021169672077353257753391950715903964356476456096251062168003878783739557597710956190074573728398143071822419032111692904974664498038843272889969898923300974994640434576759721232482543258402978426463950184165292946974407160916673341, 1757707681010953963053605910521194791103210795241848813714279922735113583841400449555055777842294546889380294090132026410626943633819294898687322033204394205854566685884524221889427926837906884624787991659062893703503303434279879053007264239048226823224401, 142063704943757551839642371260330874420928359821042528324768477555596041865345653991301752111213035632244034968901346682052524253420168560756225506304692153351405499348533735989032329689767949779928514871225826226195741104224997258147251708610052894169844⟩⟩,
  ⟨bitsFrom 44 11196006273646, ⟨4993654530066051406361230531696542883172645692373597320344998778470820332071475433863305662549410363566088303012780916786707840663763930859586828965448541018532128587843805465498239222497202615984080329855902780518731736930351496017493323385998650968444324, 4549055292312862605277396611272391038883560944243951628519868978723762610804330751071901574083014995766374637311598070224668419790289348695398092991557182401020689958244113320754068406239653051575305083535476899801535842506912752422699682820762651777713230, 4043065985252703837125829412011064876517590998199403272444289544887727119829454158101870275777488022853639637872323482996396628986902539664433721594929111965930397357393786314437310586606100761140341284407257135711704401785118254222754474333856880511947434⟩⟩,
  ⟨bitsFrom 44 5440642084821, ⟨2710813387271551726287856240910599656147136183084780428445356654062400682469371576366960274588312458750450401370377028634324119316999513143569523904450523782811366072572083917474348073817778692274123872695673470008394414542529026318169714435934987922974117, 2579990171487131601296176753288893005900019551358044472269207644270331903528369164210396451116239691961948237567476707578479551030388456280931946800664137725922734599785479275672224857525083635611048588930665225461440738926619228019015605620435440877164054, 5503830364002481785153269057903169527060734833049405420695146848436470708176569094392965913280033002037584166856782442685429429098548780881534486619333000683142752761557304195554341979443954888179905638638893189109046274943110955587070494295194605722198052⟩⟩,
  ⟨bitsFrom 44 5236486865804, ⟨5829397108933239027804100469669830410312923486545766592574442083092127204625957811440692279976118776823526973878143462688985418273316952820923085187896794538103116485533404054377477542532700153600455134905463856238339529745070743443546106404289937030810833, 5376769670953043948788406146444474600118042334828322831791416568679266062113824814009576691628701734710266566318797782187593038539139337780850011529161618570235854867922006992838956802675466467433562666519602301088321450865756193161205924930674357451095637, 5964763985959796939890052522438481911797143550318699371676881925927348616297775955331549491447090522730075895131903817179547270137155811270547095340169558345539219927569732992178509156379455931762593382593467749391425866120373655518001290466492606222810033⟩⟩,
  ⟨bitsFrom 44 14781717555033, ⟨1774102000998566464639454810347780684471417496487800037004199016376533286052418769864300351490659170792882204449337895226526242120692641897593510298954695407896395122648593951591564621287478476487493123999912387572374364059755745371719316755738975358669420, 292891981399231368712274189750092496772044100773992182934657522862756567056692893436336906061557306064205321705687160969121467794796778253319325500291874119194497091601519575981354094377256029266280809534128208796323379895440020566021590047194614346747507, 1371218065309073724172660870166551927783272158366260447484464616829234442097000439162183159719246750319817580881123588824463783106342275158506495949045168948363483353786179339918803318125670163794771275541603027800802356956230378397503261234337321354320700⟩⟩,
  ⟨bitsFrom 44 16546814010395, ⟨3286164597994635433954752720727943954286304641512101318736163180610527301106361702860916595255161935184972861636737788655946868484287505636714011585099064728768329826139171822384242359647519297699899996549971293988855497564823593301583918220784326770141113, 6468719815293523329658795894894180437199098091427883365051490825550440192571067361833663735838489415442473922254592872901115939808277651226342308442622491357736243517841103037744014668065663647522916198462601584961063187801812220929950452480043820920385254, 265285127883739124866154934811058521077005983414027097670890362445556845599603370192801007740866797202061311085843723655554651621670175627210497503729216776673736269625909383369104193014243371152184437097113549629420813038194265090259497076620300489591814⟩⟩,
  ⟨bitsFrom 44 9057535361887, ⟨4658790237661792962088873721283585439439408394989461748624578756958117996435458162384119358755506392821281447235795755971273447916979999629585254626716023245251601024360050298218761749353662118307916811793881983531360821360126446419856447484362607622372382, 1685761942147219648181809476977302043119499535193270091501559621069758466856345554211681341276721716511386004688371289472164982148627771647941861438750025370156142147545866996619064932290523084325036140241716983848769583808161086224791154315011724619040462, 1223439743490569140280001675305652423361695738755393558644171835775506256281829934468626296403987436490286700246804898242148843263342769216132760313746516397736646042480754905322784910402585421997622400660537595305438432933028410536726449225329490791425724⟩⟩,
  ⟨bitsFrom 44 16439602202493, ⟨5423571093384841971514103312771845853461321226288125257381141962776172381279427233810995462130725161577325757741744108097115757040300127794974023512579195572036845123496414891544775659938533379396315852923981229641199216145613020852903402366852813102728482, 2224954384754691709863292038452105383827524867466554709801056697023417933365525299727639825146794153108590805261184698401730705436847393985473213538210738894151171788364219589237334514090592525612910611390541173637787644444392995476314409985345428802732926, 1960841506561716577907074044427328476040068441407687116984951010485854341442467551002656226288610469714679306002349881240418616812106312466145070932224736017091310148222600307598011755215957358645178688812495384976460657842628993335868344255121579768266303⟩⟩,
  ⟨bitsFrom 1 0, ⟨2229559413796651858150377400309316562171557191659046165121105320740583748596161422207022040062779599317685143407745227298748576224383596876237766843975206091111121149531875267394930352078864271531824540274989203480788047355781571889412428608812740820601003, 6631117467128100525818900738593923372247794789926363546271003844058098159183089130887674124893822959143387110007179017137127587599732220843517491359588593422428112009260654501615612965062702651889780072171145951677907228387343298299737235548318931010777558, 5603744508994540905516571263473605621803216175136882546572771668830196556733839013048746903019493210328112416827092239485990785926617463462128965024949675019753547378921521304603497050142781001296891690234328373474123980428285061767912561522884122340359029⟩⟩]
set_option maxRecDepth 16384 in
theorem arith2 : arithmeticRow 6797908831233550451469106768843437074637324897726890600420260816467451119392251206926287028127874983153320850135283726454309037451044161969257242474165850734089450908460819476017198797619297286139746153600082316337783590732130178127610119731057759662668431 1045671255381256799179988735401236282823769404357312813477966592288486558897439041213088298435298413036966751289845212498740045763174421517468400759344018045234939979833048074640578478781337180460051023818596485555957937956178045555818459084661220740859 6274152619708807246780047220237505725678043342627400089443050458627386910332995577249979394316273321266959687006132095201132264838468891303456521162864265243551428837432487994952858623003490767079802862161847233320220384432766881526124277526319297814355410 5318428286161472736451392884644508334024408600793716835366499805850540347339964821907153758148718260547248818848060147455064461004061397026631631915335117488227083430674311432402861236160703159322262087577812729158872398416229770009755554766329343943484020 3789949074598020530698539988468328871883978028233525314459475411339146478413826084449089400575105246108150660206332365652344729922357478942938048200365576260760490151657664153804164119094723269000848286958063280799727746186910170083704991114072258203863454 chunks2 = true := by decide +kernel

def chunks3 : List Chunk := [
  ⟨bitsFrom 44 5084133704391, ⟨697902738057158430522980871636571142334097088091179084726939441988084286342917218524929105077068902099974580779412788637004106915809227543208513546077303715546399199542816754384090097594189945997645407407853486944619832032117418259436072655914125874700, 423575590536335866452430186709196575110282090844342135212806461653598636692158661551180781724658456852765346843583229478732781102949326666264938889921456998248459268806860623144352638242679012174393096898198375063326375648189713577621468647315111643410, 374967169977841603571143378351209123281064571031091117684583709260306099373050358903724234471194058889580472376439489535523667436215268236998000953448799806772548269524001403035891323399501008702972727324327050935182481874645819002825548284288516601772⟩⟩,
  ⟨bitsFrom 44 15224478489928, ⟨553144128564516551505082443353912201255781672712270787041886347295108398704681037830005547723330111395040428753520849964115901168674577017355697796340669404985788060298389538393029059092718125305031271572610004199192808437746695929581696032610946509184, 990068041599115837510353052549651123114423819601767747656655802224247673990238416060205630402734975252969336823845602518491925605894508886561054751416113598477507547612203075553923433814838553089692624860780656273488613783717652574044968256005760772951, 764479747558154192898808641732645172400806108119598011729808156969520280463416980161284275885305708720221060544093961395885785933896552536821446977382394635712946313079551578486170089825805825844078369388984468535346976080567925180138980822219087143218⟩⟩,
  ⟨bitsFrom 44 11318615717598, ⟨255206307056986475364795111987692229961636112965023511376071450063786706882640982624782476778923448805369057267297818963275699119541925754466397190478726197007068902606560846384817807434459463640129364639134778493703218429083468850892264233138282002352, 408339153602358495106286295276025277540930689690398134363013277392088848892862519027983227425565805157176814429971274698151664624228939136860352938123202923414326246052993529066105743812238267029488585218792550388550385700174387296700346006331040263171, 970553557144783391712264128256677104515694931091121104343520875780565277844524499478105899860650495441678591310129613446279846702062550911863753881477516928184536205541147058104464508500077365253752450690493701899560845589789913030494503754745306929225⟩⟩,
  ⟨bitsFrom 44 6957405270641, ⟨455192706023132485345780462080627457253166875675584445707747780352164794264843845068769219797818110091594861066820368768772883221001808259653488001160893648633821844176172929349650675190716952168540240283451594832156721792195674766660544876752687397934, 379375563575124446363985441294826846689385792919432629150188938725196289828990982679421724379936445240293809103145942255760029735303302707509416209874873732168880526276438070417416423269495971390764031149791479066857938412059758022656833509987180346132, 5442640513186367874242331422447855049570137851921527882842991753641204165976714517904053191961732309621262950475870649796874924218794296674905762687864768351092100245302206744611490549062169858816171060128189754962707585344797655021279162725502073691⟩⟩,
  ⟨bitsFrom 44 4567300532753, ⟨516356349611330450165561818745553576323880906349731363994698115671674864799214324826430832630018892035383109760540071845433942525332650766803208883823994386643110137971652227689356368459472761540499304162634364091899725450465131447144263807049593495933, 427204288253530590958449414825669541587613346054450662137455238264901074916560842098802000585586733040617207364677916233260765876316277693622024197223977469674337401370712532939736188752688321990047492879305450126280896391607456374698440214030435393326, 745325671378879803095849619989948304669302753677635641225214404827144526996324799091891719063456704947263269591298831294988710748829697916208784721767449744848955838593121289606724494824746980424107067261117734846487359071045138448492221690477321817400⟩⟩,
  ⟨bitsFrom 44 14539434788769, ⟨872114157830856677421652010139050281594384235201917195277158225640826674033790688577212228215091529819385065051084733906196274765117065186169241751464410556643394062474803070324731802609933545875979848750575364631444202735069048746818560498851824065126, 164747572253850809204959340649206828262820253497572055584021356266995481419187183198386853597368004364348635731019305563974950213511812117324226125798864290709031038242125546562148588428230280704188468548945883625831841510663594855308069916111462404899, 795147640539840738707849540649369346005181895113069029908309070494582764468266173543217962992372454592968146411579684831151691136130099726607562497182694632341463840395016153919029058599770090475177917579373926398473679286543687838838055854416350755467⟩⟩,
  ⟨bitsFrom 44 6410270452859, ⟨429777566602129519781476777841288599226098974890026265673665670378877485336052767248330581896812017272233499833085033342553081290509257849556422410836387610313331874373907490026627523131738315082263139558799158410630863610377656558464694448542057769850, 77184710943860341906477860498607032110045562438955855209605792084112357409107700806046741968817915207015463110905138902166598100141392893715367155759898246648247792379303188496152843247778872851939875383393339964402781892424909281545657095182826487907, 444781709753609585060929921468289224521801047987637284013477082286362993662919710040635317237805083980507665486041161612956787109561922146542369209966972362659753039296142563560031678064959526411393212854154520167266158755795294248719654546974450539787⟩⟩,
  ⟨bitsFrom 44 17538499162546, ⟨828949340610198804273305721630124393178107752977009150862669883642685303899758637397419291179367332820385296697443500526157494284690248672519440913903578787107186910260024273295964420952698521974009931818634276059236654078933250550258247458561007024587, 824693072993082824123618785315653652795591068477828014186882151789750327664553664648252054419167566116642305148394211153137540871055287312028567786707671813645473438659847251363398023590925699321893147966751907789573468423037681288051185501369214277400, 567497184890340639448626280510087310683717079906250820906411828332850508323266533103840571944136896866079866227091122146155332219271168830908598402958797994339720714144511260235242343924908562517428978791112549789123160441292254367851449556737982733257⟩⟩,
  ⟨bitsFrom 44 14414849113090, ⟨1014953874046946183887965538612949858669528544109990125347855163625622994352573474776206270249318477456528473901829475339386200588275034679072050957275742048379225957631030738553783417134608378210635490393263474635430826109502179297947895356530414546314, 23508595069745944485297806155969120703335601982111881696045680294023225591656795895380648246388070362596874665566483091818221468211866787274408531343799532684187376099730029443602518091234233844065554746575517361091370491416748963525410717519174922079, 85970716417546790907911701606865113613790439354882828063621663982521504909747151497927466263380599244130928282916073372419202230188922115519296178542896479148316278045023752305403474176293900444402097362506467325803644921077623661188277737622244805712⟩⟩,
  ⟨bitsFrom 44 6314678826406, ⟨992095843607642569197400755818869376349273901484385352904550080433567777109054055598523676794498319882761531516708756322437156914281092897989939347264173802175554537763882918178645292827629575219654471626606994743954986614533149190099504518131233582202, 799461826531017935828840821376656556740801656365888372739268200639662249841689092040356096076837185668812900352937099256151862837652497642866486995819414401510569724155891140561396150035991942158545990130075563318917353406448029733051461087324266035090, 209149921638324458312886506792926005459871959658030603146313429102667606033778092838091756414289918087640372840270106041135181724834069143738448391477381120402880136281397151756163230585202511476510952973768335226970010611128228279968058787472568719366⟩⟩,
  ⟨bitsFrom 44 12029435582748, ⟨476966225425967516226625697153413574591034922647357373191866352103211899201869059637754679022104087892652420689503389833338392701014082338121952623953207083221967391865899031783905878114666835466490372361257262686781986617688315462007972284650455267607, 173160037787494054568691034659401747627185460055845763448639751183578318963093335237443551233267380835264632551521981299599240685304971144564365802230480831606879697701847885851620363471110772097670806041598567096099612394860947754451551058814588223093, 2876716194797297314896740659227476581159749923865672656416306880070258391198233674014203264841661599587033752717609685440166759968059798375581256631970523776814122523218046311631854612358527634404588283444323191470525110982203114520509284056259037489⟩⟩,
  ⟨bitsFrom 44 9974289406472, ⟨897854654585649026428012420674781974642043273394516854178622768162935541677514915253282697045446211089741215922740987856599470418874119474041447224619637069453097355778265608719300478948151598908445769121728904000779862511791018774790467357676064085787, 138150839349355579441786886230147949559579188080434502054793761348505874200890898438479239720342537213899606170149150542092141309647764144187754614171006433869755553108181218240300808649772662963893371062470451360669464079455139015026785113446400676564, 12500917978976959324990331123624553379367252008349630812800956551207878573652593740387882363192624921525554944054676314653775313522226437567042356262725288571114767606538348101668215722423510972272565338742705110004696120646299255354818767883622347011⟩⟩,
  ⟨bitsFrom 44 4904054883919, ⟨630176140077762752517082213297462670871179265219340618514253225825889520122420954438910367985414734513227074128127378095671097395762172365436225084826088976530761484659972322395488057297818156601541362343534206571567063060645240234242952282198356453342, 410453973737625022442136369439579879334153972085302289567150774758454246040479309722697157257889427456518552124705531396576848092943534144088858549914559952562455697498323210655816295263024883504090140930200072948322789352094116510705088241087329010783, 755991848949768116179976377519119098821521838222371430330969616553196650766997628915030204830977000786545157572082333628193031825486821363770526970391124243211229912916109792479931727049105148710124183897952247100986581835966998606119941097984415474918⟩⟩,
  ⟨bitsFrom 44 16686895306372, ⟨339162847822660151859688889650578545192471007195749468156749187647836494825275892253016910523674732567164044916794619561081387394291577611686415710635017645439758037470384349391470182767624030561670064748220265373318142244881004949546594046401740338232, 32748842713870638433395344345588403300901137178060526835359774058629376278951279515618690624493258427971351814153288822083473808420589058100944205120940199641839384465964718790326827292937015893264398859461289479517677635772571709448809386647963554003, 282648823857799702090772440969888377292100813883624945870292527333447810243317287998952734020415415506033798684948215109106515982835840638386800421724405898076223131872547383727497256782820660143202046219458962832051387837315222145534406148893420117739⟩⟩,
  ⟨bitsFrom 44 12001536929923, ⟨341428955650085726162401631893927830112734044947371865777610395844114792256605585034809285937805525779138485050699992491686764093204418207332895349067486210935228251827826017904050981918715775980643075657548105593221712403546230523507970540991931023083, 529857920080572062695743372741916240027344175434398573931344246676988987387532794095261319026515474685376083493489259909804822202150151373887055478233000866312125857036688754837854617971832433108072935341393489942964098261480450273877970508883151917856, 366130500797467885425955401088445373539983097820788932581721374549983409701420026501307789272267004276168986067548900821054297278736616343207383340928006523038972892237005122240937360147170900697239563572063726879395586595212623670453500188676236398036⟩⟩,
  ⟨bitsFrom 44 5459658257593, ⟨323825857989121900009955058106236016375800854826114177460166889158366983911144544942836172920412060088036106849763635412772863889227857615201530385422138032856053782340375243781589581774459221897297505702566270010579379867199672174237867390535176558372, 1037397123736171843420363775714879278933377873807933933655326560166094735529972182508230525387307568388952521458712298247124133396015840250177131232467791772859315052628357863017734904822021162906228399306680622008376764579104311277450155238109448144515, 916641885725688108152438629881124256713069962748050939522972683377595856742553432252534736996122744493260205072904146752522354207026369958544740834941159380297753811824590271314215784687305995385257325421483796089503056511756796023349213175044694701266⟩⟩,
  ⟨bitsFrom 44 9452931001758, ⟨400381817771964110088896036864814635104933135327808383158784593088119811879281127193983115383075641190123284840128131643105767910991268274620964021047753985283709267146969898517274309219272233079647995350375894624676557553242847021143270519662753894689, 810160346095248799285742003935699984018641966229631956190976107580661814891854422498441198389006035701652127934844261305682113352772228239321124640322994386568493818425558513448618788221009573792026396263085460092314482313326535040004790080014806185188, 954942026375353414853640465006198524279123437092562264447278530927608645737466297839399328160887402298260279871761366594266774992364769525802868528272332243655912378741790433125651750172098554024334856711720822730543195238558019157530175435053498772165⟩⟩,
  ⟨bitsFrom 44 8847953798020, ⟨851750148015298128851956715980641319137953599559013200979097377199502356780183876760587652732511420812416896679402173979126127710881738091242210629242522957065467465723558014360500549511135286819723308647281297131669926539280276587222118041829685441795, 985816646360321154963930912796205706602997059525560970989808336570942705147279682234501282986567225755018751521458569260254667190886390176007886513075223311938106883730999176712766823373293080452611194219401423475725941017889193620424357086778237871542, 312767486811400046660659133873623554247211262318821169344643305726051927993824824147722386846965442258788443014866745820376060117488891810685441683699958076471663385449848902384780558976944949631812878010935680184149953131860287524538307254480460841888⟩⟩,
  ⟨bitsFrom 27 46439052, ⟨451272016326550747142050068649050151641401705794801198284104632400385024102185375656443643491577820188957726130252976582917745171999505766519356434717251146565474756968866284446734891470997767927830679071701364730264487840202179521318044280157231663997, 439902694596191114117707835584449848931937394477997323596712620584515970860447804378384581696887244376706843626212250132760992860677222242224660727775943135116912184122473032528239488455769372087784009610213398550853902636166184062033621246930509625503, 83525301313776036201857952460175282636208480596913526949681612224794210972494367643736670609918672844055278837589698099573333170456004226375797652317135853480418410447903725317575349818230216717578015676753317411510908342022157054370612181668310421023⟩⟩]
set_option maxRecDepth 16384 in
theorem arith3 : arithmeticRow 1045671255381256799179988735401236282823769404357312813477966592288486558897439041213088298435298413036966751289845212498740045763174421517468400759344018045234939979833048074640578478781337180460051023818596485555957937956178045555818459084661220740859 4506290774632970041327785902861214679887132366965799228078650412582306855496684039065742278225094110404214453493668146964796127308330430483777055610226048457614916538088452206302731805890399372265644087955166627132542715990609152999341024902158989 385089884502177232534931638395686125097440703580618621045473834970351877780345229830893473798069495276693860577523792380651032593720357584250552517658312821303984826801537665219058406335147265407125487900197394966927714277024044276168501610703239715784 199166179639975144995240812674716326381376668640381636973016868809344314469413069202127300821733772520828634811189973908596763632004003017812704145557132652652522395298240023803515920146581035711661638997288546321992352613325467748362813649217321013906 326165626117683650656149956433783171522247784120294927001724719784150171061947605849063118629667388384048580613212779776792117627488403825106799623727446008690227337824283474729491549151316420508995378343287345779330706197865593319582303873079393671465 chunks3 = true := by decide +kernel

def chunks4 : List Chunk := [
  ⟨bitsFrom 44 6902066511258, ⟨257656329560439759410552512946020142734814122589535895994999108861280447813276351404789183964837689087190734750236505853478590647609268432455752003562967363521057620349818956194986201904666563200059286924734893172265616746413251183103283079842492, 3725088677554603328192370505577950565511134286913213991579773793013500481824837896205342986279355100008045159290400476608650915098009568218910009112159939101220363211676730173679851392996026233556867671748088415204352844261510578260094279054778912, 1564020898325836754096029336892225989987693037294108604439762100534929817429851960861624219316437069552511265518081181111632846735858538359569408787802817733936296278805632914068594148790544467448494727584495007694876126803241961414185756536278201⟩⟩,
  ⟨bitsFrom 44 5607625868932, ⟨1224834623824598607922722183321680250953423936307747887024990106527912327235178927333861074053322933069212803155772129544240045089220045039975689730892122618363355781466645333377206903311189685120248232743159763146835786213998363692755924778663161, 1786140628254992310245119825071513072641148357633911268021815470529687022264177249299075196080128742800216085970960843959887514371623302109626468101150535561188345233366070890235727823444590008143236481838220810871246835514374894706526998040169738, 4468929629165220571031998372100133291610696180154113608891957263276959040133364092506683138960548385929602052850876377740118239268639860718397240607599368759439981047130576872842014924452690975582170594947519970517236060959604036029113451490794920⟩⟩,
  ⟨bitsFrom 44 8366126368757, ⟨3163930626727949608413813553653063430394223791780458061196581549295641148436344483923419527764237024369486202526043863302506307429092569918762516739913021233622820192818791920976454724635157964604537408177805660899720938223609400596002934056517710, 1823974548774153680688233602284986146350320861495226931588254648483078743398673107591008309213169344958495075071841991056756303172961896329618428207491024556194400458199151677895133381540310689183641373038134502339352036934795910395097852818983293, 2451235555335034565661003042093059912526404142189189252636160611128393055325374745562677809428142427747606829385837461275784215787536488829187600913938196467005384079951974049990261189796379468785327477994246278307270060129864372516453196771577998⟩⟩,
  ⟨bitsFrom 44 11003917693551, ⟨2414799732972750076726550986256227486083461564748736905318715683471754017693092250532193070830657214776020836060936282963581860473339433119594086584013684986986303870753672286160262956725651557120705007668856172049681357810654749834463354002458594, 4254453666771447449198662510316234854385776924323809496954327805106398108052006742406948809760486340536814925372278421581427702159514051671123684776119075435698467011643119087305715559065276925609011439117205176672308915195485556469383617570442236, 960118639434891308595305759239398214246318321188890643219244516194648763877251127405804862262886533292290608503005157777719041291690284805634548893930580038188383808846526005068205805245243306060697758170581412243759863975914321194742041012251661⟩⟩,
  ⟨bitsFrom 44 9461402046811, ⟨4217703992990861380442277509610643918984003650111439768679644276907101220371038427137653408301932792907123030215069934308440577534562963251208282983880083747370094778935412429238069055787355220013213984871069876693707060856184241399061667376733944, 1794071867927067272194379386264334562873075188962838926978983476946543622216248877714336894507103544102994931237494592794576004093011744290344933998243980124514258241036769647580562526150670892716364496613353596832772275946698972860953675667623459, 1735333360973119667160661628738616429017752328547356015781518686290197371475115381974187762786785960008359520003283312096967773264000853803487603587493056369378570795482085804490940878486211130253737589324421557674680639295780329495841832547526148⟩⟩,
  ⟨bitsFrom 44 11028639599690, ⟨4261592780983111161067068119013950504238268734020999694497040317621710087913485962945798112626358402593028676790243844684007575731010469305123503281879528945637313857339875848790022567661584313537814153300902960692104971193676187090142778453011617, 380407314880256563392712583310925431547396684172214466168173547778113421010320829551831868318105916381113322076752261206898932906880298834710756890944140320766248106187359697557055113547433936666982818586833774481954633148873673956083537601158620, 804105931735454608146418672600171805079403950330094605110561071815673071292649403598109981557068459801449984904480567526610765188838315828620295042389339412411046289773700000187552161070425552154675665423684619123457213856209501693742349105942983⟩⟩,
  ⟨bitsFrom 44 16276981761723, ⟨790541045840504321345161183665533802128697876316454343608965802852042576317651800015608989362503824016116351458433785985147882130828862732512805241793801680661066346834395651984724354269506003483342327279106672583896532275983198006004038833574543, 410687648732653692436316763832777879397831345258220319384461701773943685270050673609905068955820800808901011999166440801601758153744576849642802573671244398942253068475898183822507205707968713249185384837805308430853929646409058572789488241503309, 1471946683263394196947343459531718275920735517513577708591957991428417067949438654404127058819400340910980204315621381965109018429157672177090973117232172818253739366151003486679054233765835949924600793968986246118753550772899538684210828149275791⟩⟩,
  ⟨bitsFrom 44 16643451553734, ⟨4285031374730634796278559251539596514563318399991468695681121206645739715241509099905160345771744784548508264136425911769422866781528777377449187323660201751207403273791762839396846780535758483459643073426488102311629523803739807350800298076235092, 688530673055740886452132997014174361930244964800419188832629649380762418940991212380631942137188746804982394579544548821100004294824498606356605062060082191643057807368338722850364065087189434833626498648670224819803348773232687580980399533625519, 2865642926253888494422563526981311086778528984182950868680281190106477913697075575162092454256661225027320588965736212011430329789934169175057037330718967057765858981324231223188631510383270868113248062622416892592913847634930082913734268853521180⟩⟩,
  ⟨bitsFrom 44 9780636546357, ⟨2192054035334037920338124461012626877824376699720520644531048439330274325376621554672519286790399559992569796123700022278621617650141919846943360730323304369089271944831458827312182734370275287943957908282022925683982144993948347327417792099763729, 2031477128849711190949558863203960959025405783685912174168422115810550920006365162523500336818617835963028686409187183822662715173278476938971698867407178837556539241902741543725982374266560308145796804587505010870043071856524940467211541121787119, 1428210180117707093522344237927467550784265610763472006377712801482045756843940635608486468900409675550599662151417768623142469196157996360896652798594042978873491370520461409871433485230371081431170079488928308604736412970170610019224421051543548⟩⟩,
  ⟨bitsFrom 44 5555310847120, ⟨2228929672894230817422263585092219201500941183988578272676253879373559623379125681861790338512952819978666891516745457102867860792861831222399640187170108028785152505215399798587107935299318880227872157363947603247893610834705784452415081278545834, 4187478227035924629816700093022764645943944668846872012503351783054642979226864059362158326102715569763545533657988576807075012753186807583971632133268368322930398563197642533401818058448146268560061690126519954547663049028034511939599859068443959, 1007832227282249116869739704430523289439609455567509968148022372814700881194267545897631196643480118652146449129101308186733279875376798424997431495724080785310607707975639037491536466505873537625291542999737678297567567141080448959163156883193266⟩⟩,
  ⟨bitsFrom 44 51808846599, ⟨3176047738878525271408628687670755620114496564746619625239216242593553957107736192862245769542549273527405802800849837477836473765924944072398466535116350084597932340911631708814041902374640512535549105200497070913273724302726325035876054861381397, 3306293141187533783744437234576962070782109873570646640403528053892709078412624008238672007221382249071482718116721344960866153007619058346857753505658436477714938710181867402757928034366840785807805176904413654667675018131324890963044180904268761, 972760900717197064538111184439942628755599054798343784192596688227982064163112248915062781657029675395324900004467838774417725042081358902963661522788315428315586108479016713287742824897271575634412731735327176059099773446080912596193319565148596⟩⟩,
  ⟨bitsFrom 44 13593095811068, ⟨2794350388889149906814519590241621201515408362860912901853916280414462149626225220932366704959151593095584431772307253049474965412462890612425661167780640666646018401051702104732808435700223002787029102271428241562081974565669348309025310027549403, 210126614741939846241743334786449744138843819840517947434743987949295554614292368562552623328911932081276067339790744466067943793422654823720871662105823514102729298927076001916126632460363506432809838388012948365804564949089584550326971551450823, 1813525558989730204421324693076221124021209045716838264369175307589952324687767345843546755979931433242320631198593186978239534511382588213681011153864212048192427709262394128218992942083212705113284615798105223730434158592681393568213039718250871⟩⟩,
  ⟨bitsFrom 44 14834604261925, ⟨3647140521891227051572051993113383048568726266903485908323380624062610453581713634930304822057281849441712705981914743247107186306472883907750438375202992374403434511587692017568362750142972703843889665214401302967070924464544124737185988273658080, 1669994568408610531513268116410265544529681721149972183166171705168593327457452605965652708641191029673178839751902526533556224791591367735589490840147940445479459664853333692914938646622088788247123601590969347646963602043904447293873959820255841, 2131869500578269774156640688333501607688799994742794206931543259011136520634856124879746653053342214178663623127960303262059900177746365806377447115357820538180903439677108153089697475865622075203010144061617223076996720749893376044226552450351033⟩⟩,
  ⟨bitsFrom 44 12547762475444, ⟨2146930173583777593898001062745493178258563770799718259746269735684379470034591599078764241637747689634100981293846772116882194683310491569905943489977752026172907362230557907483629561260801752212863898891731671134732158751898869996222721358387933, 125156580429370583981258384646633335682286097580349817362400947151922415561602219994978081487684188525173330860189319693625868473907500291073981248054938391437692024981397281134667414216863413124221150755797775707689833234984556864697096366070905, 85979754545459992390342137305996666557544376605308863624296487666083031340310404520353391831729223988758686503027413284974616421019181560089138516061942261658290160562957246781738538135278446110643552812127989007310130456991408370409941152661263⟩⟩,
  ⟨bitsFrom 44 10542305941490, ⟨35361670881471105640493132346063506676744840995448325897018347076130390597259451081079746817774643593951026184631354373295261268746770050294183988186606451982675465979557342811651878832475445030549188308497051770424208337803662764203111279634589, 3849052362716528656086983754645807463128635026203535587576763559850800449651852936495547571332084779761928053768962616462707834094362981384585373051391810365294937958667273660616808545505041288244751340406946463153192806234082496997578536717642747, 1053986422421545229123512462374529096970488444121391590970135764849497290987998112059808901898739588669974287143638732007239207346620733857860046417369711512742565717589390805745155970401593911873272808198484768399360118218158541306343030062329198⟩⟩,
  ⟨bitsFrom 44 16852812425060, ⟨4224912381055165001546495920594063722865723398912697451166819805561343503831197649726882201637132107975671411502883653187874340828172063242182734289325748057714512474386745375276421217063812855602921646877952925805083492148415479164549612025034024, 3482452897666774919229390202813157416703883476437666430965200330968760345220071309371761058070346954401149093097991755854020845764594147146590595632384247669027966780512461380681833393248545916371092469424936779565615147184419131831027742843111086, 1094536397134605289015424400058510860082024981935835045846217936676585652833434985208855040933630399406866182391291064876937842511437109217640581140042091056949365728789226280404244156274001570589393447478365371056178160868641040703672416312555347⟩⟩,
  ⟨bitsFrom 44 8360841695589, ⟨2497925683329445065249468430555580761961131412814334942787542370573940004779130338013389977202430241408497425316147101463294479344754767038635456165193157177507183622536356818560006796464547812397034801234066489930709040389160514721349479268268667, 3718664992124204149218000876317670197294466399635594221746458794262105196963947840273725946873901481563365929829658753766082687625997907564231665676597544193190954229166540663910944609864725372493823161042610173144912007459717158504205096380654405, 3135036436544785516165337963299132810906962578681087832682715622203014163647282758789131554343862138167505354200660270708567232800577102578830755129239823724906654014932687878622542839918413786389698561651895191858197041857186034378348283176053018⟩⟩,
  ⟨bitsFrom 44 543816790429, ⟨84501260264738826698756868394437276628477586340306807442326016516943455900319459053853711582568868137754911165335832710841634776023215952480257455121896458329108867704441586509232743061540644961105707741996003759722804951472729527019457842622336, 1090875829937942120600583597523330441828968680946301991268123148950649780342239795395843991041046502680989037323044861533403580418353061937659514249820985649658683227251666891145034474959917727343915175510997478512949408515717972906578353635415580, 1823708548356741401734457531853742564441199687331831344687922691150674536934816131078695031699994297910335512119019557812063128188667326125329326427720621851167091476901177726963286826925000395054636581069524599311818842658653063778501695735854024⟩⟩,
  ⟨bitsFrom 19 95968, ⟨2523954093390725439858682153767110661950854626030943661487976395380135589692989592702426847079800593786494136502691316051591202721237096070449284404855239827818214017539900626994537094194568449984268476198648439864601583197657715552010578560786129, 2692301891889860723871023027179240868844434095148453936353588475656699671086238149516594104995098923189031366635403289349620507278155864458494019614669840412599309991920401763356007222797310996652373963944306328317776338267311793580736989384149183, 219955626261338653634606832364035930145452615095751669480346041002558117428342762834810435860666033236010983485442296777903695670778293056168141248560003368121368637581054730049886157435968890162573849007930768533674362256015336157533566369852808⟩⟩]
set_option maxRecDepth 16384 in
theorem arith4 : arithmeticRow 4506290774632970041327785902861214679887132366965799228078650412582306855496684039065742278225094110404214453493668146964796127308330430483777055610226048457614916538088452206302731805890399372265644087955166627132542715990609152999341024902158989 19013885125033628866361965834857445906696761042049785772483757015115218799564067675382878811076346457401748748918430999851442554054281912705575484547924717286701464002854105490922020109153122713540785836422052468507620015725002649108112795596513 3192570476956322043282419091924135609958046147466281731169085082058280577745766693250982267642063247731815927224615149026282749540988170250125057172936551743140574464080602173257480030556028663493358112382010548404849231852633745573364753791336736 3409704345870608092060328399047295519827542245497667821996098478579982129128419929693759135179410276194829062505269568976175033268777828019408075766869340197433270934219485582720678273771476133526720871599320988982990226788046862690212797202643706 477960931204591746018116982299616727977748282046402521295836980576871933232911437513217075795567647167210944295642149852154794968644267768186479502461301459496280802832722845913193194077822808383491556365530612492099711602741304103589366211820845 chunks4 = true := by decide +kernel

def chunks5 : List Chunk := [
  ⟨bitsFrom 44 13450035016240, ⟨8700886974159217450893263853500026682767988482781950041650299603774381223480955864982281001404677277299393646449107829526079964382688255868941103259540906440961974306018999134462270237991704651028994706878143382508429277084712662427621833906305, 12952900739917193409227250136591414886598702770116496144490985542744123367606785967357163688351914324127986187651720386337957036579198569375961013439106893755220252060143226211391278908595009138694114427710240464825126601267260766843047928063770, 8732449192478888621920343592272939276820847884198698370586684745080542744343147903002029347362534178561743632973052656636276339365986244576793483602054934689703857858462191102006474589977568755548071223919150973598519422965302352436729232726936⟩⟩,
  ⟨bitsFrom 44 9893575128059, ⟨14761856150432421119051381633222616807305705023721306636646331143292387027839527987183291473922271125023900269823233325649278064036134591469578773564470295394578657598743039587987998982787689198377065960350332066194522388978788488584756062356024, 11169926095786866923633242008996315196464295630203178519494045897955235841080698132572165247943972855159071923350334611435404218150878503585873102561439862209342168003136482144670844603564256514307077312935031438374560037766499560491318078581820, 16876029057802550539327553763382905283872752521207744036320041936163980771597795714574459196911052771855767751122451845433090757557786301661773182707895295155129050848343776378293196824314236977286192764712033823515565842360883805986121010228690⟩⟩,
  ⟨bitsFrom 44 9383355177129, ⟨4683684053457392318799123180302176327205808462652133054801841459426360321531233906215882984314168214076956966487765719182427122857373626410312498462910861944181285001776567551036892642801465672360213046297234625211610892755445341276898415062472, 13156995375515936073580545753266142450803308762442624385977734996981242095708534201347273305623791445366987989332933296691508539854719602879195236265390332686023112109721102983443573015161705512707143749352437376501617223576276659888338472125798, 8147723444647053253756529096421102548894348096034866894403851851101034490707942303667723134498635372176246270489103800492970904050570676340752061794665095064954030122096903033598521286025409633371772018461908342342518231873490518290006762791067⟩⟩,
  ⟨bitsFrom 44 6107456364117, ⟨8935867113880776247525040862374309698067713710442930664260195651554605581934396337814262361286818986181292060437377412759488149746683348212078917838943215275158525583772933997816215251425975819315704538273699746548738850190639571996169332208847, 10811369319011549309313168681209170616460537230703823685028942502335869849921873575677840989307975313086514505580920796383760316741566332553899142894014131976110389874127129045027934935441917740722127919058510596609976001464361371506421422374819, 8782916107472259448272861268859998725564240472821403906978497402856306343310580854582651639553066276063185140867696009171652441819930043644818613131811186532977451070772537833579938598580413738841270953785020702760243497858982652817049255384600⟩⟩,
  ⟨bitsFrom 44 10423067203882, ⟨18214663983696291645203126819054446785343053583458992801595848710872399674724253270369219687906189774426595484855585576004130933707862538411204455734014881268822807722020744852896370978852602916794830245940575712072271076516763707226426527455812, 7958126140785811330101496415069606202910552111352218230206154904672826394741800837274184955345421324864917892612179629325074238499494775554325780549637452632231061790264123238298886407958498228835800678087733132422096074202682545350807567382540, 16144295517115733533221396779419633404503121108968005417332043259735340556333469700621443310687313026667494531817743117475423906381255843242991955808045762709995321671063279978364240080809211226029337541550314839158136019755373693819714211293060⟩⟩,
  ⟨bitsFrom 44 10841648712484, ⟨12468865166087733079687890674690367501832536232841856088115275354725010445740891510661343188200574181043239863848928985537781880869624336813941164293473967685781382622731499597957728867425970145609864832738869861709302873869290928993411745971678, 3383115610129365661265044730540167475061502783683562271745976070081674461829683793809277637715692227903175305953461076128525417439581969085775193104949582466984208189249125892150565282187243363007500916694060511972842435190232014858120484964446, 8884315107683273125921296983194876595989103774014398394708465669067409961120086758065564938445371416778861605459909429406405589361881543726719712439232218036402801990875030179052534640023537589831861443741561538292865664023871410421118682578799⟩⟩,
  ⟨bitsFrom 44 11570891001891, ⟨8739564964664869702660399465029561365995926005252015790522261211250993153512613939322805614929340179054592086423371537350703106263785757297897910369771505618847540295637696901622418615005047956054879980517206195842472820226854688949758511614357, 5414891417837074447004646369705551749678538530494758255163236730101249078415181156965309450253524791247366864294776461513338469566253071519117568081759473607868455444940227422861074207605709604873035653814878789809065159006306582080835313160669, 10495833924693148533660534665636922983864628140324168084153728287331294039315451311054838880291430850846365592804932104802582269926224108998310443266651813854196679838230858417612610555334380081545270358503373873486204701319121934880901597981733⟩⟩,
  ⟨bitsFrom 44 7332466350189, ⟨5966014205879666483380513699654936673099768934030119033723413720025413857121579686307398945485486142618414174282713224507177509400162791692451755991693550715652936503946246683804063707358627004619867547040071671741957759822557021169033131198986, 7653337140559565508361542600417550249660464534720585243229535949855949095227903683220826157530116845446272212650340610370031970891275557561419753461588961588786723758638818494661083470551264115239778333425634582852535740995424490185303442984803, 82029349699888076874166037709457656424673823198723592839506316175655104742292426892782830304235490478367328984848842955063666086919810997612294801369709724510614419354070998473505577993627684330398437059937336545694379729977847247480455151553⟩⟩,
  ⟨bitsFrom 44 12221082097914, ⟨7738414790523037457618524418438847945275529160877534481452184559082486834063150578396466453069552680107482002662938308647729589682532323289279146642863615309952638395799846148269555290924367769479879804513567159766994156480404653175502385810746, 12855492575320898035483327252371450549538921347508967749436041180000597198512147017418599947712584213224939013657598349318942295685881660919321146784393553034469815000543288617574848396847697931979661717054786351852156995860030675299097042712562, 12486589594400667803334861034711899035970379002004234800822645920395455646052063546527723971617011972370956205523761137391587232543754721289669383855609131384045174210189040250597901296852206627131640290116194090438048165192278555994383809944867⟩⟩,
  ⟨bitsFrom 44 1183823143792, ⟨14875015454795871610572288702241539235453691528267957386459864002956173664137502786571934544707515875620781828016363447025783889178908398241271058488270079251032459610354329819722218264480454045358371672167710804575387039274275061272653728893759, 18570532468259845256514549828340379938445709706629948925691929463087693078004345369516328237541084547762752256305647549646104742897911789503920765246883559736818660658406878513836058750832956743956917216573002831615447784705474037743761954445820, 1839763120736551602589035668674974500812263259868155203708658114906824952936972004690872663118563896933965130121565152536413113184081465067458129747906084223667464762739335541534199245317536426574986889561970085907744670402624398365443645363141⟩⟩,
  ⟨bitsFrom 44 15807173882330, ⟨13268016757333368685412369524521503244821921728281842756098532898051737826053675896588530771500522155625626535536399363691990419776018654668479236710436374215298369803220442093430990577855798664663927843475649874099865164754139898058718273438577, 1818950415243636808383539485094797242159942562456196855462413281518692780899054022072472285477027704513323104364319013666616332947702423757637322783472183738269702452415514268129232462948679501695697275172705738753438921422609732224071597752289, 18946159247974851936796749461443107086947389573061184584523816264851568914371839785409160239962900306834821132787120246770862767779429259274082840662550624304283063976712630388887429175619836661486301061151072484372311701710893894170241882106045⟩⟩,
  ⟨bitsFrom 44 15952191105683, ⟨15844269702404866304974851969970552876826643134103413544695921180043953806589259533914295565690818597321204200680890219841080802078626857738386728705593515738923750010026226182921447519850702263206709456198545493162877361123038639749641679508706, 7013546440543222785353840254783405718912453915054160988514485038868933387846115372700690125135257889392456181070370129805014332314515436884037663355858699293845682663768734089413140984151822423124510648497363126591300230842595435810508156799544, 12895071362843905202470391730926092424119178656195015029719850604024696278987143090852517608098075268750434017141757281838577771793433974770921270004787798102765228924458749930882388137642873060096954540094716348714073139369228031271785295345398⟩⟩,
  ⟨bitsFrom 44 15732475604328, ⟨10606534529143490927651041401223387100352507646008192961244829435645699238811307265369928951055683256194112095133923512238831202251026406144426671472464205183866983139294012260913914148682553488215577545621425158897265720062613464567042977738667, 16721594078125874358448337137274358266052562822253732648336098275076290289460134460903603105357231463510962053404065252124881151379596995557482339269705265899290215517142432065585242800933936564799161838046164812862347969199898804626488207442382, 11380812887441242823300453370948249770821985085417593202341717411171790201988928033172244796438190730524490832580961779656477305148738035010138421391355291249799303412257521899262033737634211971298707260316713622864651398114877301431674173253968⟩⟩,
  ⟨bitsFrom 44 10881309665679, ⟨11023022799539461428987217016018631797272143204452919008240772858916307014925844144429900389803492037176790109506354125017671014849654196795324147523113003779230199228810979994806117409810590399821992158126431242670634389094939620091352358012322, 6838073411252599921146462737638031788246469046265895112399729182601776965988636701170805044534919431598797000078236750429466782004895585819595298641514265765141719250352657773579817347285146531395524268442754982567488902875968907829449512126582, 13616348227100791392871982683308247715717043301194875060127412882844786199834602916215060015725030798278346047169442937716603106217478922225405019432495562087666815356080325966928590733159037266074348017999317918334944696827263099807167916330771⟩⟩,
  ⟨bitsFrom 44 14118070113027, ⟨5287007926113072698718262961884934521248186049028402998651218400160578103990915215854856078552267935912286510783118680874265104233185494936340886113191806840160569068930463239631712631705379832088839618465752651469827187078663762783717749093632, 12961133680962763031819219399944197076400626001851548206590601430756372338040651164827817909301422194295638381279377123610988485686293368483613113889772657705547834719110643037790762964808503138257629388853733390841028512200880362806938542510481, 8568255512656383779517482481931938446645929979223297677675382884974444604736930198612305688630702022297166008382707207067424511151454508237091515944421607833720145250706812948065154379257070536111896153482829973437243020314118823344701779123816⟩⟩,
  ⟨bitsFrom 44 6304503847118, ⟨8534898192919582307442985498009476887718175076698475088569893947699442662000387975319746968128249316947961994266462469028253773116830502286209795305673641240665752109007333937538537599254276471756491094032323710150008601606276472130828818687736, 907725675956651729528314467847572080711446286500632849374324251558201053680187555963309346999119028739880323427855894861764199662976523601087556447981110299277106481108745515073422631628754123604119812017850573004268808446728452515461909353743, 11583141799059741150124671217623511114685013183226374202476889555038952340612385046376743374447903448501573397827945442984433352331452933171113003197832558208725903720905278507490273679870549835692912194938936142630561100835110656834832244685790⟩⟩,
  ⟨bitsFrom 44 17577371072816, ⟨8547724338165396929969271194114336533971581436079200798055587416826854806095149969311801245278057015886533193324674460763629116835980762957722931047538376249051258438856987985047616021302825202648249603437521967852550789988949471760961089854520, 7064116043827059073017623656676252644546293894063625911628948086342928023773769046109538971533139235944242992827381156661845530507363901384717406028189873934736906779253634711496253667491712501906931267135634970514974875860736270956984161146842, 7294077913975684639044561669425306402803256213645434579238086086517435612804451336172151532732057264595847714409834755995006815783448602920467861890004764474911602647075250933120251052893484852622179134531607583761567558999583329139820983534432⟩⟩,
  ⟨bitsFrom 44 5253975282770, ⟨18746358354059395673334170753687681896927795517248540467779365424471633110550030001081540965206298408649576251388581595637488739146328225058472437054750685827112481604307302027105824029605327693416432227733869944557599583735065318160801660488283, 18655093184924565178313676842215193393421860684348457892276796139230203984308662619123624305280027162664539978449806955615431622326399867384828340269079443512910761231187551221436565514851010173426115896689105738343530035400459996710870527077766, 5950571814688686360783515424058292691412873671888179933201925638804769977918255543763148613852796534072642060962538318990161255835737939116825805554137458164223723743085975690327893418659049040038019919917327222541076013373030473279689104735486⟩⟩,
  ⟨bitsFrom 11 1598, ⟨15926078341290999842261913387694902212986028305543239312040927649348177440703640054392659983440216665364696081447736805990387579262215619215453503552542845498678909669446479723312775469798923054406149096907803547475622991127294205383549380257407, 12654406575574205548583361824463853139180372362966388406184860711133822933029780945971325383777707292162431008226213355693079002300739740621711689877423933782255053637521026770402044757652230516330098129258683485879760046266874518046834829285768, 14181712190377569320442125561117820151977035305942099766226823975852061322054077421530417508967231131990593588936073137648641493660362072080068300851437392691752159443274094617497690964440182990650326955772266937272695220641083692063648358299950⟩⟩]
set_option maxRecDepth 16384 in
theorem arith5 : arithmeticRow 19013885125033628866361965834857445906696761042049785772483757015115218799564067675382878811076346457401748748918430999851442554054281912705575484547924717286701464002854105490922020109153122713540785836422052468507620015725002649108112795596513 94128144183334796368128543736918049043053272485394979071701767401560489106752810274172667381566071571295785885734806929958868005118557775869564438283653785981340759619116736876940476033393399930417429854213748212326112299360527413193679738431 14160595591242983944874702067744562818104026064907039056725030921792717527870477766614273267833911268836564359923195578816400241497767267469597141315608201234252420064038784720434801591550652801369831438590684229121386774701700491173687896283715 10422776054629317204693985115215686793140069876330628680308729602184950424810581415700594382249076449119099328799707849667896620221390295118248049546438662671770735715492178540389964666288726019158581708223935955270778256317746919536353173909762 5474992542121119409415712178677441624260521402607331514361717515999396042948426197689874718670639640872755164942358629391560095822443486727061589715645154821679983840404412040687722046279904893754724702487428034307959862682024193565501159416046 chunks5 = true := by decide +kernel

def chunks6 : List Chunk := [
  ⟨bitsFrom 44 12004866437997, ⟨55639135580180249525944083919968507707784095298567434378235579323930689346457794601520584586708111845213956864838165773370935187918969794060944602595320352161153511067551991513306206343386313215661769646393543636041514649265672230623448089330, 78885033980059129921792252905867187517740703724469527051418588425274473482909581890779967619630199461758707891705972077836879694804330122607101151015259523309582569393665562366020182125078120666608897666410012500816810081907231082434202073612, 16478744825343448710337028530178373108596961119311940061756298530221734084796136666880102499907391537691974306670278401102248164704652656088744228020327267882373334904560527192264009361788237408135482327661067780650225913749563204103189594521⟩⟩,
  ⟨bitsFrom 44 12414151574689, ⟨1841229706975983936586827774353920116827442008679606293842084761293149467751469330934673647737678962681497011781491587242768116898906843084403674648432703715266062737700902187735878211127474227015263355909062939545194164578249655227216347902, 54674285734314909554355790639886863899073239063406331520532403520813101879276332552561862585239340234539915733805087398766595439197234509235303321004952438842986256994944599726331497191345578130769605205116688922423855264645073476234557101442, 75985635246571148919633686618107460937937310093400218966626444433900125854178397401654676872590203413733552116578074557747970645420511787344565185794537230138722057996678966505898651760901276372851134404202068012586724352865322094651029916142⟩⟩,
  ⟨bitsFrom 44 11272482420565, ⟨51834157645330040137054579506497882380688614402229052310669751418381407052659695465140744977511569287203333349671012726559694349602622884082401881479148503721688653076905013969777415340003093068634465802482040465259868709756858246941869673795, 47760015805677745918003023804662695253508671131267737668524686051381005592769081840927092621354773171082050896978896653911511732170169209489362738003842443168526227236096061582264241719134660644361844855743135513349304697398832149838994746832, 23705762668538364236934682028262779384024667721002240484427037597350601825115068533563647055149001799587097707017656248270739158567965010724644387711973204078792221589692949699336704584648152617389420215213532934193446958668875655289815368307⟩⟩,
  ⟨bitsFrom 44 11687186145956, ⟨88792399488224429632791713033825501710830625944417667970968858020897268464867956002762322125676483344084114783434896521706804582009725433992453791197046340725729104575917792763833421383144196896356936440192375449756396844734800479311899769163, 82944629977439995551392769661979378935447128599935049296045428361785460116810634244522838508187602736923559316363688774292225726889840862039926246292426717929813828697813995913007122920984207367666864484592070077907618675348127259034027809159, 73435094193781806163672909446169408534245203827490908294629563620249434783635630149474317695496802879734950647939868556950945912416575504919261735745878079593677605656805482566869729728086279885188091679480105757911174040192837521189395012510⟩⟩,
  ⟨bitsFrom 44 9806781497598, ⟨26104278560154419791694769253236213224620026319551898389196951795174371775122226391145322079157658991415671310973741253337051518151575556944541319640894324471573773907929481130380925021095267539939913091211748121023327202098319141538744749681, 82793053260776591171201060484439599021621832331067805576315934022426409505445980821668904463991277248643611970492303582797529512959637300756492427381521029257064272305022629500205106260177626146371412315320265052403501868864896345770251166262, 88252201247712377339853909748337934069930667170463687586070774765181333399818059956804020438968344484822910487168833372250668522887070765747643695096640904320605384147739831062743507568414910248011795616302972060512011534949278026170662460830⟩⟩,
  ⟨bitsFrom 44 3588331127825, ⟨80344060065858488925974437755502028433124367125903962758182784252718101711171362089788849358700337016199613145326151150171286293622115574421385550603825807056092234944285027058531379136086390556534667412095960819612686334809319567283988414851, 9234136242972190953843614601905628492421313333318922010820845367957670975538313278195083337200983155698515845583487051679108573650870777811011052676084648969389140616644720826459873399265005310457070014994163831423904901169031238428546842795, 21681926092540892462444487130234088743915948716415743794651486990178215963290965922956971137446680962459581650515283451962115016061442295279281796149341252899706869340910842184814390175648283858676558728234249793777614260493671233425672700955⟩⟩,
  ⟨bitsFrom 44 13882339625386, ⟨21319809372356110900779055882013230896315330330908674834106563569707858631433935286008712294397242607422976530297711866391942832417263309656755672012734881196662089602297222791009161690733358626998785101385062087232121629211926984477279857464, 23740939708712776364079828018453985150108274907285560057816145561236071993025969671896521661285577848468835941943783013512363686838338027980337406805654847258220401667106831926972888148242705015588373338948777474630547426159980512588553542385, 31716667794392256781749777623177268161989867744327331080719153916690852168790988665572354034807932750909453371745936944974708733566506865336738728289561975478521247189524914810141218278298008771909140770179774172792105322569161118014463457903⟩⟩,
  ⟨bitsFrom 44 10332636401913, ⟨1821380258744566722085353451280501824653681253743822664404603834566319752983621749499879174865972040540050227707845302282518114375890997638254558661478674505881016439030265628048110577789266779959469217255854854864561236402515683280849494117, 50662846992446647008916159132775617337502620122056557321876307217550625099135669214419034260967179630618602913294940695900274409845059987501185081268030469845172786263829184426329337229757576844423878648942491627955508296245833093634055039845, 31353846314339012076469661047277421411081763010072309820708714745196735444376127758623793928060558301419880443002631523321414520182351423782581993980264528975757416748129752983866755596684000736719413808078711283609497938726714783744805803670⟩⟩,
  ⟨bitsFrom 44 8998560455371, ⟨11372515480705031536047209678159155946241026942419179208871548011744484808329924420308270194016162466856670971585045572545536474631250460137067815561466305150538626221933348778909780029598588614949846079454253535338196144795991062618129343287, 62549974892883963751510694023061551130101606349056864835218634858685533538925251192966743509860366757083747441025582781412926088737061371537371598713988548509982931025394470322184802869790638598231833724998453928646181481838443160054970284270, 51903111764091363501657205115312996528209085542531653372133067024622114428459432122806130122506298631317960116346238050613255046953776268245812280870379971801087364196027933795637257294005883808685149898824098959144288543363526461232162637190⟩⟩,
  ⟨bitsFrom 44 3145139647598, ⟨50592908632596406500502965187355780546204814097464065068703104208130202691255697684870618859578010105619167607431959928578296010372715431313330403547537814464997298450437713727616203634723116090182893412600252281952565671297248279045176247600, 35416942873570627953434188832914326097063366511334962228961111688974518361509305006972542379984931373145323548153086339474516683431668351069810598957818734853811485801594698517050789759714080843907803306150337149025947861646915070476325837859, 75217146838162854532404746242287892749880166501746305077545168512572047066124993313242508841556189585155094377563244690855918606349156152102132581854878497831059158138776222120240787505693024373858539642392886597294450470806696616695710700062⟩⟩,
  ⟨bitsFrom 44 12977673109621, ⟨34623254943706856093965640074013957011340849388275256022755085175722126439496667297044524364703441835559562365319693081958555170348211709105552655091336218646766194213868201573119264908795385620312268405540514195794929057008928639548756197198, 31124771598999326213934979296483032226820768851332483147006185550250808469531995938393686090543975378886543816648030108404375817979337835671745057703672059866586285572174872771363713634867070996536361361616703459619786482328440055231668475171, 66430398508668222979450966345993589968291480118170615024889628025799981943334558450577691013876415631505552792803798617798576899392200276031500940315277617646470241856212062580702568804376550851307245265746805936163866394117196140662161921787⟩⟩,
  ⟨bitsFrom 44 11668506206415, ⟨6978052139680929429552348636054549450103080252865539775680487120153700168424113751130787435688516574995025236092026459865095606624848230466262856773859653260926470622466727917275074092638003991935466590905319000094415817774541751608140650100, 7944202689876080830487325999824787655101089462239894393558023508625009525023074276041903350882289204488675633559859141670896262401845106596002874812964668905254268072778146668026028804616988437828607607120194852753219818453375021308443275226, 59801297096984679039750477661895673891144478606644819501384158922836512871518031456150149133396916909233859947015905827587517852378247482378732112187446230490623098362110684016352145531680180397163503152148147858806198471865860194299109981296⟩⟩,
  ⟨bitsFrom 44 8601646069317, ⟨42996089293549775234863370748338080159973359073716998344806091640039740241498564950338776591474931318825312040563607336472241739792296992006968460907652769155423498818168841347495861831379023141320404273280107052815966642744392482347175698070, 38991625044573800191099689367999700782976789572929577970328771164102298936790572963348834009160272472117548359219139824887291891250928246202792688193497016531828452708594971664571037887454722169541716223019004509767860199571795735561225781995, 57262173913170174908423195216466541149672742907201481735615508867078761119579339648388956654259796654497774485282448282277443003396171088568520553185201574652529959301438726185901907787449135397691840242540255223276647067880797696855343252701⟩⟩,
  ⟨bitsFrom 44 13617374475560, ⟨43385945597026508961109191436244840797852913750101599812608698437459688467688209049079231004031906368999751949918303385447088885173995500029881352074013199349116238221280395913635534289013715555492489800132879600344339412128874235426817406471, 53739190865532446261080912406796801465515564696855342254798160264676721888052320236015853882417483007979021983909902841617957240052964941065244549804713433131343190055430220782739445377658295709469484135976877844869547643841302911385437101155, 72008415625250883516328175232301382697844802892232456188950155649370962348551928120523163530790209003943337146487111933887430437595987513030843991444676040897729385600664340338923051776471116524742256644167519473993207670378923215347223213353⟩⟩,
  ⟨bitsFrom 44 3178098862304, ⟨27483590874275777283344080281165995184685658595570037592541216949018629542750885604965008230758989159739567949412630187639879296948169378317182782232211300922065504954844969104368070274118596955498353620357025015792516331974736483505046651630, 44388256015952106995647065739735958345664415091227468538444807983684685079128371388008270492851330987609924447033318829212389533123514029154377641574262113529534005940189309399224081969818681569477762605389839984502454088685918037391514216276, 41848414142274097699938342593865250716251454137812750919824457521203076205774918505228663085529989296208327705308136159379885093800149176649964166229501605030633822301733784920248382222339101934670687052594776199684100167546339050206450747286⟩⟩,
  ⟨bitsFrom 44 16121191635315, ⟨64406603899747729260861636306855001881572801254995388192432999020550952754810744144646380416084728583327977945848611064399726366534262543531899270544601614960047209352334085946683855897770021553392345988391864474883237650101363067367043564738, 88070629215602563959262691442549009215705088674943554827042930811388917515926798641116407140393857787628358011298342144864661450817301815359822658093591240270373976348420495179775699135289672572908370174674455549651940182974874705839684001896, 88812569031263019723324668892727367164309859517474792427982843992222443589219516859159111863919069691120535876913682298674390170940635743042830619429370901418629266303966946855702369754811703061736775109560353519303675192325193948308970396629⟩⟩,
  ⟨bitsFrom 44 8716922473063, ⟨84080350582372912193072089123006876170201621597369886110331087969814717651110533229679636375971438102853148454300117124386005497444351809713232328556327597199051861061613856820294015095276986874533877048937899787940909820848906504568290973662, 79153146023040333510290622405786117549827542570604387103188259716327440609629135470759500763557487541925781669081852990460922168597222503039186253104507094994496129028632571020539596522535985724714122800508116277820084049078988696424891650162, 73522739079195538213209190694179974019314200509647091060686921622459508556568283692319022209475663482460565605136831338683123849283844374558424222345080917361609824865767299409578891218777051632669759395095415143097197348382821457079964609992⟩⟩,
  ⟨bitsFrom 44 5808499823202, ⟨1416347757472329730575846514885632249046815800509253932865079136536023905253299229102630071541277744222468630947915851243466864747188771337655451469042402756401244026644999489534760370844857272073192253804867693561028648770511077018838700618, 79629816561171027433887321491083229650444315692500267616105256607810713276716498684330071394760488647112613952219553385655820946973184731112945489015462980305317769615826052009944054824658275776015638102690148828039857298320775059297647868192, 76285541020400957692499515153518496373512316298186198110812047705652501246595612340298844620289783017281021115370277104756209665838482997243546133521909984515067823549511028673536057907460480876922506775254855230798818042441419403431142470111⟩⟩,
  ⟨bitsFrom 1 0, ⟨81909425367874534285143758975379762910017483126449336901873985320855379958374307192188297955304854366150743123173914274331243783230405853102656239892582034343324137741202271897659599362230310737776474613061701930163219257328456266636873456865, 40818452607833860716975670146803376891621164968570639689556173280642997176566780222924033927990344712240533224443933980333006181917564263003841986092868581468666168687923370221910418691404422137840106710244828822280485536569192201141259672304, 86507321252447208424415750610313926872918704135306907538563388388764826061851943552991084210274575472382723645004563296940731403975232607490649996442094539253127523579967457681619120672858637503598243247160757374670650874515262248866276228028⟩⟩]
set_option maxRecDepth 16384 in
theorem arith6 : arithmeticRow 94128144183334796368128543736918049043053272485394979071701767401560489106752810274172667381566071571295785885734806929958868005118557775869564438283653785981340759619116736876940476033393399930417429854213748212326112299360527413193679738431 87642592349473739635128997892847345477703233226624747739014681007039561551911368970365612087119247273087323915954196396619695461807733909116049558398772814901441951952098812876887705048753283698552983192737849528503811760946441679821546693 78478120766455986642490032490193001860414668658097517437273256331004399500729552226998118094454937679972629459706886653294938545071112453931306176816188877495909860219988099913658028704946248657631987935172052895390043631594357283237390998587 84317748292847581666046763815413264938329552792770912431338358307631612940173129072387790173088297163370366243371743504945880107873091386772642498094840327849674970585842870142820701382514457132536284669118241203250490267863569639248864551837 26571813985552582426514289497720773790343856361813123031920111307616070329488462661533877486509188304383129348372496393712857319376589504784439700959494520313496118639496919683835008990377299876114592536645041243227216322014608872588625448271 chunks6 = true := by decide +kernel

def chunks7 : List Chunk := [
  ⟨bitsFrom 44 1513210636678, ⟨50576521421621553839765128840811340418098505350178379568006697075743827531222922091111755978546071586587308481305655510680973492396795021067017904693260790459932060691691571158369943642015847857896435215687157602518407060075381476279088038, 7103157442963574416320441059163989958112993137173329325605149956820384196818083703473779886525554576494113508116448095825044617664595835545666081734070928354814296743210308476103515018602361874728598871184199500252287084193884443196614967, 79900286556747534835554276985018100609092230294487927705845179370661551312011089296692279278838888447634787575105231101149181092166388237079769082426383714277167691302323600527474257415269248956055069379989854341485855942260810649578922252⟩⟩,
  ⟨bitsFrom 44 2380666986917, ⟨16343883934995134394452373539184729744294469250127804732061737388470889879551725662116841873570070496772150668270825997801589884416775027880435929982667336124880078548404529628650586435555281760835723288062319091222425765755243375593882771, 32099776930673094777442693322051631458132953392780779024362684709046002171567186630502597005380910028009489705582555919160374571791007396962998316431837046099586681376991967944385151146315914181158516957974640480178507970485619086156410117, 70209896557213822793426208791962733991749038080120009463712597447883036437528038935225223884170646540057994187662228220745924294806147281841259742863146099129184663740368679468239423918066029364053954292433110281421403746119909247787686058⟩⟩,
  ⟨bitsFrom 44 3123475882441, ⟨30302870339143429355479435966938524877981201313223132638854573898188375795878802029788925417297722741404684931949761073928794871402585580834396781275384518322539463133821728302911683970329784694213957598257142910894358118171691893980964590, 53915807503250533577861608251365502559637912358371619422721125125502934301419707972561009511786950162260721390515848438671997576799102399084075245604278287522692763302730294359129331631298643966038913872594154625735001249168930312116357910, 79470801122710418799233288246203771358757939618290563073444370078537514223744433212059521760726013530310236309144361856585168186520654897969688729406686626339071463469618286210692469011531370674411526395585082246559775886293986852950967055⟩⟩,
  ⟨bitsFrom 44 11110016807675, ⟨85647413386464258599576236431037707592469871887598784597677122924468662122339123557077929481899163839828399853410100664694908756874282050448433131245907002905612732143648440290142491447321722267110461150592476438172653102767586394354687034, 63607621496936000038969383912974850895832306319331575913755787291994225947889450187148683179261128650395111644779742624813730798715379360043555875665154743489154340632984108337865741403320753613931116917198629925585715354818650248702933371, 82668400464430966960190805187862341153674641825287341026597945539813106015357202393225674203765204555779186687570998943851573011669965833838602661989268715803937236815103856799238942413531590187445018517908634951466536154389168348488581366⟩⟩,
  ⟨bitsFrom 44 10550750000749, ⟨14334994225273112710410172647101778988120835982743269652158195870778499266791657015162816939630212100693675240980145942485678863557384055087367982401457701173371155187256110907331834107812607300532924566074281827819333578257243104966928785, 66441574849379835118105479655737027821687290205758399830648179452955033710851207405008909235288867810961853469086495373383120054952861943774764092069631432252577201696138133195028503831058968432557940369411972009076811680549982767006147260, 26891951547719638086977111592579347162094941678149600039012807834826299374342953429279507950585979431349132774606403720984169213284135430335899244982581731728414765373887822980315498771056678188968600543324522993627303949288103052435689791⟩⟩,
  ⟨bitsFrom 44 13933413861759, ⟨52167958996681269516737863612262121821057247917494469712541527295481365537261701462025025514129032079645484550416180392047398263143069962539854503478242688887571821949722727567720256003332526703876852326558519512242445259268061615525415507, 27048233157824273588201906668861627292292474959148346255287085456598051382934901955279196897698667556833566754083967608889134539952207164795436437801256628263286884945449242716929681544742279331472676664378475052018319025077666931608418886, 11496267840135248787606203620122511580399087563872699045037309792152821008854798211441403746408230715576763112033201646121440385453395417659582502901585606822507147344516888506113996827896967752659004740119442696879681084648376944983933205⟩⟩,
  ⟨bitsFrom 44 1278494231817, ⟨83986180433634495488176515828815260278012099388370097904117015234720939687680885139404146717823960234878193593591769091118281731365607037954901378772159277797218493802608393245451965375725676929427339207084081704568975789380828682632367863, 40618098790759420839793989018558614874834489514976177107394119869019322223470050977538958163779282588952947016840725996343938309181518262550042334606958609877031671233621358422736302846948032165633610070510859670277220969818764893867335436, 29292312557145100651816261668593134807349775843909437030536857331332131620322325071297811548113245900857815393165213832651273767754528441416104207984007807028572567771870877216242271927231873703026004704496678331207738734010692489532050399⟩⟩,
  ⟨bitsFrom 44 12052847912858, ⟨36119076137348836513676731613680435739724944184077811090918349092851192503530712558596420196093699810115303510846977642096391592367914532171889807705393288198238984044117590511903753317085538420657802570466861204194755885435437045810017628, 33266542026860179210492730769923981978949064529632518004491536657682372022933168947209244012758947216106649571644449687984014697063129309064229927998356721404108739177150633255793600990065855403766919890759684085708414047253977932947525873, 79106276393590897522282745171180315133645189222518307028610107019662424010339788891730788097710372282531580150311795530455787610205926672832263692335646486957680477805465087367651174405598213511635820416597104865418302166094008763189534535⟩⟩,
  ⟨bitsFrom 44 9072645505393, ⟨58820405639144397878818622996699716131565770878930861957809239914098197668078522104597703934223631714231393757470565223647593146119014875098980079760560051323381768131838460031941121056575466538403943311301643121375065228384964352890059573, 31556786455343049658540095212111376810116914445119869179664421700206570697065765402636933400283801848431477381224299484785101644225528836290180048674993153035479955440052552636802455650250660286776960155898796650905936351387291967703596194, 42008907054788417535477046152390764825502473328421130425188947322013378234141054137336979452123095579440339652388775664056792022287568128478999646803032935266995580354430754609938556730741392772035292246561243047354037551758895718640872769⟩⟩,
  ⟨bitsFrom 44 10300322010998, ⟨33997988961332042074635804752992116955508939737421671981096340612365371748025227642696735269994620420061185726178125345863909180539101479085461032403291549956101514716491134217082193250980007757527459083204831535912168464016893950375521225, 77817488817039159876642856097994635835549891541576536119919874154961143589706239620368294561950342427590199035914564431592561442326465957902730897026338328088819388145026609385805451223135983183759926532798079125242959696229864584023158479, 59660252210053594117039827281543416773401949401715208000559017424861719886637533484130763507924986270078170738530220357948497363179390828482683202350653995536014643449066839460928621470872619691511887378341207357625732486442190695240782063⟩⟩,
  ⟨bitsFrom 44 4044472362948, ⟨63800663380420105439307072975688748046841132769739672785157971200280044143891238833665269356289654609681949058190338324041671460715782804985839429302592030490667593733491756528564174992433255228063278452978773060325841276684257241047207870, 14704565891512998514655297710796432055651054366570222004463395145334119195423338331386941009927690918416320560249546618144193776908173244354351051857032476422484356229915433588147532291875092516222579157323716238677620686610193375413773920, 58787307402978400802460387689266816033232063034703429889440776034602971791428788308561612175048727263494010192129639583581213968391324740508954204096130666941242038987488709029849210614786895638739171929244592359776130404504410462034228032⟩⟩,
  ⟨bitsFrom 44 16040287438024, ⟨84551565812521258049115340775319764221878699587336564050638417304645929886606331208281452018187243519693528610167990757689051137280571663634504732850239029428197493600134050361603377781447657565306773299333082874145829567312187836268893124, 46009368012318685539867920548902581273259303448191839630165534391905155246985417215837384242452683640043296727844584002067890971844421103252133487175679713410146696146958925171210836121572438139827913889101951814453975929116665357827388223, 36880570591522562565969370908997563780289390348770473940524040427666012700960524390292676691514346922397558149737017018217397900213588944259225751276822566965326284734157945939333742062256869161111974364412967576731284396014594875935986926⟩⟩,
  ⟨bitsFrom 44 9721134476163, ⟨81449918618269610964077995349591167873689441930928038627372923851841820300932979772225850090930875405217910260215168976451297112818618214184712439236718994447976570244484346117221879733205605572040994033654408329852644982010837737605829526, 16929243999246698103807868524568005583618826422567061055160071162583594463923392750808941793307256112158734645619006852362747113410505633939778609241533077066383856887149135066736065492100808409074212633791427094422605997256419300593718795, 73886809808188877062570508983241785113712567721687536690241567116775918282757933985269844229217220165800263989577609529086715757076854462556131101736456985656335165407259137943826377841644998804826898420286274492842441084322959447820397116⟩⟩,
  ⟨bitsFrom 44 15710276848768, ⟨33983022712478845053659234619695450411154500265697170065259793541408021148616163705821735248935779553733963006808344929736692403549360326065010050459943341625751885062788875805479540959035871336527162601961094599295338709062226591342330686, 64752973655565811943867742675169301215955655438264641725059039010198916611552599295914949503368139643558083000980268586357011165611172276480002626750140526386494046353607475734411658248194803801419451443697287535791028068807145586767385007, 46657403661859033117022540376424832046418903743581548978384326453144564957854501784074857979181805445762454638787890500885960491368382878308382443804371540397869696428524509149847130502510418857496303626716247510299044629088808538891749313⟩⟩,
  ⟨bitsFrom 44 13656837484743, ⟨30219142544637067712637907394359434368997061765780891893618854019476420104801133905528132626465809016817976363137341186432585096559553215854099427125644925413019861232388015581886455366058000354649039395344853092925515946748521228987603110, 28739111401039438356636872694809132023728953439312320519179832478526275313619913989499598669009612363693366332578301867887011640993172273448221864624752479068236460047740954355083705772254907594560464859914130250999667096271334516074028526, 53120355293577033733750601486400143387070711108958918498822019456292957588796320855587668867088484655170216270848701006885243504374103433344907355956948377568638600151349112168639279356896787558462001856831499088774565261711170017993122781⟩⟩,
  ⟨bitsFrom 44 11621503145420, ⟨62719285591757766100731346325762947719252465524495035937903835523217083879028957366510371412819905964396442718507408509797143104514040759552103992503009791597679715364406322380457075242155953985666913795618939838768308238334584106863973711, 22055444294818438937706715237471849731046853291634619605221175625540507169728403636743396592721353754017612724989771370894972385772064110657523415738398136192388557979975897677707351193742127878117819776729993534916029570415412881507097680, 27023926178956576945307213000896463424636841280732711559472155964781656905358269898942552577586833946869427979811452536281310233894661912315666924632873867678618333174463625606962891689499141742911491885182988235240527022993934916828515275⟩⟩,
  ⟨bitsFrom 44 4302058338561, ⟨7801916739665702426644169745588965521834093278804502384306087251594516942478933916966737475065957763196139107357985462543278120192967146765005892350398036632512009874900029548760126202137758862298260505727138017936881971788256383438844273, 26202832684274484625230783987476538097739462006732147795649823943935586724612582648251008897962040064280630887970176684999015741785815801998635806450542210849553590866173354150247144005372176648535340917594116020729592997867710730829052791, 33920133995031778520788941796595026527320723297723662298618590039397538107721321766960203786472472244034278054053257762713278863425665827597826384370785309862404744432324824714769681635897332058240962768965670508099896363628032527525053793⟩⟩,
  ⟨bitsFrom 18 185596, ⟨52697289941192340818478112452874899117899345734444438707269380124496458565571549683869557947475387951252976821065574511224298639041206933004285448251415503388303211759114489814066104483456284591977925900168934618358110342486384456671074795, 28558890089601354584940690116952161973133306966640765131106980218050307543267458379473378172656880304546885099531876413679078373475820298099753660301583072415283029430808082112161667530894053471655940794980422837219247794432146236290761124, 10689004156490851262970620530694273270405415141098622620514331589607691767093248107174945048531132062779329490054727962296320080828625627692201183163663234129778656811356074348120813712154650988701040121312901066080234467999925581319483065⟩⟩]
set_option maxRecDepth 16384 in
theorem arith7 : arithmeticRow 87642592349473739635128997892847345477703233226624747739014681007039561551911368970365612087119247273087323915954196396619695461807733909116049558398772814901441951952098812876887705048753283698552983192737849528503811760946441679821546693 421514897766152258485571577893227477857406926605724653908051741063494692959822329561426587416767565164315700067846291189855526524487872058787665054747843786184157226306430870250440754504446537382878122610009904727538663865039901949 73274276019821599188349980813192374478944426208535065324502382733993917995273202626105196576716495306309611279352258260352329753294599231218900678415264295864404704424585581720373785268570212460113468328120237222940023938925663878424888209 75121693647861033215916929083209754857556355655009299762514750099503870336409654760883868727880647741112623174256658853842727315760668093262465427259635818133555733578065438355629689581200171611561853176967835022485506962769151361878522037 76992814091256148170712201402136151391638533614762970658817676319692882956963408142498312115132551442126467364814677696019240836194588799679162976981091873237136647862709771562410117970322737025367040840788708466887267529019313055542476074 chunks7 = true := by decide +kernel

def chunks8 : List Chunk := [
  ⟨bitsFrom 44 27791696328, ⟨137487049853693233070309492726054443008573059633760384204218539269244053502186864707597525698389899086701380675982177681696112634248479694395061511197201310133776042679851163830620188051558471095791448739740490682631034898123243805, 31129155959227345587411921661452735618923705720402293122627055890024117737661333738175793426637755670424217024549007167512821027428061281072621508959407962967924118666624454746263456472265599661252586593326026552286585184490393496, 179639505930720663080410992659672567709155027277602976395431545795589092032233508558216821705278165756598499478864926813495180006623849753924193620116442149730594470069010848086003918559902540625898203556941451765992367543075802322⟩⟩,
  ⟨bitsFrom 44 879840802921, ⟨238709242034692008976243053365658075855695373749800887834414050828275029487911105060083156198682320497819872516375366080266790285235585075997880131036131908577611645238729224976593825412638831242556892255990419639356953083328152130, 281990356604263235953147394762518374343372676754330510058517471166707271204002150601206763282118947236914014741739801159599896464071920724998639527347087042812136184386929206124384156456670940587309436395254941171477290048155615255, 97036148414368917977315139853341919743457711132578755445331898306748884668512666463017673942430895857007031978585837148412538482808569480178963883602651634981080991014644813637908283691015243596521751865285161714784644484732074502⟩⟩,
  ⟨bitsFrom 44 8731246194363, ⟨35828297428765508479371141408822531264605460893332809558648723500162871165052427476683333399044916910866266538178009840389975290264046387508697918611039263443625115217834932359540888323107612054796858807406366973465327690395282442, 179201668757667169621812936482292286222222387613709825307755863709563041886840448354441100444210383962344578895729665624832607633442417339743831306331453383644886244391227849644690281731319330153750869311352952482187944759021322807, 149802077438791399649097003957561017850586485848767583860775533768559229779694980427435429495731954074233078960203737430010680417981989222791964981148246474280695200842571997315861709770909565786187982272926324338931714421372049791⟩⟩,
  ⟨bitsFrom 44 5317412611792, ⟨131360909496138271794617050159003890685051164745433113222103064820279571544948667547836975829513397369855798177781800347561770163748593472916987487400607156703125698956266078048399630783773448341707090416237863277707588212923394002, 371705940127518060621712728568291248712016366282668942281200838732517874425690043551851639079407550862432407617548800895990217783104780416058413544375922697365719088531631750598053205003134675045662264565015462840985330912936845522, 124666476720659841101509373929991960634770957909762553152343497246098448596233807719825836021861118251986588611407913009677150244320390152770840699869844017910700153317266417694347361631783573634126633984779655420953743652967370094⟩⟩,
  ⟨bitsFrom 44 10305445859266, ⟨36839932633002207952981546802308435370944588302466740356192232439253771302316779403424842956517134807351801226797582364939076539545747824166560075481257356995514774039281879179148193416313972946090896883615614108489561268276643203, 27153310726247696592972533048001916353664329161362995260919211407056537640506256165215861667031993567139191942913022654802810405254619901053296246563643045666436662755123054772262125406714844486803348917424420606853903166551294733, 304505252084058521111138716814189487044100255933281225917093475352918910754136549701562542030580193914622976864500675184570328960682439307750377591937250493601053738408616090826310745867915518958791769952937381089253165568894817464⟩⟩,
  ⟨bitsFrom 44 12769852157610, ⟨295966035991075139733852977679244662280436921282574804542716103264617998555293626763256818404278189875985402263475021646218111172455157767259057236218545491182979401724956750503197520791410177984365742203553224213018225054441135682, 150228567356664450528338720889136598578192497698813918265743608834816720822977868793994806276541089240243404896394148710612974097533152845256345391363880204869785542392225045319758085550477175978302620102135351679544328885739445069, 293990372484800586109798198695232549220065195658871310303989009925318186614611317541693525486269218136296703912240567904104702477848948035789257389735122132726771059754084353000896447366838267903146987584924990776996202963565270434⟩⟩,
  ⟨bitsFrom 44 2790620534285, ⟨285936603905920164204286881391149459482671946791600672586504824501449194263026682064906284666500471964945488810949841921568599982834799531258697378443569027296409802954437528816408909415409382570918539823800676094266661823332293436, 300889947794690979084002600464575540232560839527552144600121012203983631169756977034402162697475881206197311894069194539300286254048498214946942978766753931618293730730555909731113037939072313706525331666123149083520053749561094771, 184577816290549155492638150576725615348554977630898722742888882926791153010504547049867273616327759035550300430976692194439333215809379505868514945240582203807571745434218459972196048664198560550758466495440779132870269556199325657⟩⟩,
  ⟨bitsFrom 44 15415638893526, ⟨375459187147439358049967437114970013399208086800452138149478103137172620644517877389465943091572218282444521297142932106124794840758527837387037438999511623422274654241345297676110897259968430545202875886660788186547643222321023681, 414239083542607622794391370076066710533695930832103490988506180611216463628801975485986205540041664976102883387617450693645357980292973414535784831211359760939288438459860690054198788911056652044929974059941212627502890390599843615, 350971516808454641850437279589715357313233103394142109131805137288174732170313980460402170469532324075341002779593747975059135278296578777305974741237902213638465824393112643885262161672158167329996295125759226263479947316706450281⟩⟩,
  ⟨bitsFrom 44 16260954171055, ⟨304866886085221087636040054693777909285988579631139752819685932739172692626171142944267375186460279716394886562852717089472664931086093293486018228930246867036702331389684825172560545489720294104388184739084244308722389558812779370, 86533622040843605401174495378732599948883753597111242748456406270131219484040869245884682381438356149010040333077233384002592582972008865253468592978239491876015425064935938207886636179490765572081442857448615357128904120020590948, 259596615946932027354742251140923287891482434701455936022713598065548349599092941955600942623132478507714117212618000433879299759689996474175095433349665904591101189034853760773456363838537666704095574583893437429910431540947329370⟩⟩,
  ⟨bitsFrom 44 4199001569079, ⟨196711719490193490963153446004504502904754962073396368693370518471348633528681019439231041407866174310230114117848629546787518250153657560428280192947872887819961421301918903929789309627543320756493370825562100698573097040574838826, 36343711516262310380415468759917667240094044746546662197811589681201059520622184247084473106870848390786310361336675926075624401879337359681083258720613548052418295219336290840670710185430599808945570502741064960927249447707074006, 251806865375156112668882346997018443208169664444748476375300160577156333969050904351912305037792793457860844013679952204537346305371089469993575380404471874097777295380457779124839346825701454464784186484920887469253165651127896123⟩⟩,
  ⟨bitsFrom 44 5442564203613, ⟨147425772302656437108660619635969486435326450312577444679268320835362879866868820397738222771807487470907482615007941212380281935391435850662927534314093439068920954951000637446497296929519477031430485239627807024416476843888178691, 386558228453461917474182268612096871623321838557151987398770308884688250891300143615907707364382687597897943049800557083629066166459180612834392396872553809271699441076039308502143730489414478640999897636985339806572950563802035703, 309318148198751318034456231806138387276282549080872495495200211981119552449204204704137226186000557696998585427856007685971098518677373712761235740384543363622985069015683987881784878970512324795438265264044347411169583948738314859⟩⟩,
  ⟨bitsFrom 44 16490015717218, ⟨325276199092186015258635655671489715313721046995653493616276588569397900907672156029450895852274315677662137961574813870490013121307215323046538202667711866029503631838970148203026586725615081208359302498401287067502316375275712099, 148201065628168175216581278421912863321379507038864871300516885233168955859301073328619240549106921463743443680129596663280471583760423078355825156010438738120963164366553198311039362815644215348101849351605731045847061325477397725, 104612375329163302197990575904237908979689580126256173160024690024121117525659504745138947660618781360795674812822439006496326511345739883363370564911380605123741282285740569444044944364198969936722566026203434106383096224482848918⟩⟩,
  ⟨bitsFrom 44 6367238831085, ⟨268048573259359848264847849063330328112644574236720150671083321605476944112143113450480853067608781378330656947014200882350695678747748735682865580829045789661583312436442460075845608648019697488473988316011426237548231085075623848, 63252453204141140631297328838008116968040880509595197522906081540345697675017589742678946054740673751157733492570557585250619160205105794236349588586934294635298829752761336714146424229424921219631991579795823483136088574623546719, 340269027604058929798747697100676243166913839399645273082650516850194521002673399313855084108810688762332193713140767455274959225033951716274172743825539761661831267299285965906329382952804376761950331199080450855405093756987704488⟩⟩,
  ⟨bitsFrom 44 7723539417867, ⟨175124120434498615607366675790423616193437842201648463072093676743151678669170387128724136148192198452616693451854122610263800506359408454443585378578481705978264553654142484377637813930282130583686201429300365340800334271920218637, 379748453240603100078229875457927097492685938116765402181070993915324462857582191668022313705288482085431776234995181748812494822977366638020127227422939408729417596905860600644939518793142597810394617901424484445566102792254117248, 148129433969151043981677670131438738260134811540296803527756940134526930826321001563092548538496986237070111612894696004351199177419179202596579859125629132978834835246996578456728135048908690681557235855087778371105502838128950696⟩⟩,
  ⟨bitsFrom 44 6173847758503, ⟨174579212496951244966206147651851495341714522651063278291686201836683793294955939239489779424835898074901957891322442161268152005500707133274664369614125592495956595774807039478627078799062882438699256877588641009111296869838987889, 196138038390437034543776821507860920865298671546778161698779693904812005546198230840613383661109335905090194372341001940779635022662502155342068572920869167503052712279627461152457964511668873120215130220272669166923574997834087227, 67303948178282724515672556467325590400957253039750088423455113025834843933997109653324977500410242854707749481812124053119304611828922358843343317620792873320394794435106000735778450417496939652028015512945703017975508042459332208⟩⟩,
  ⟨bitsFrom 44 12662808766226, ⟨162029923763301501187028744951091494426705947791807681286088603240191747058395857980352365958295815577965644240335656569791354226570390648087185935978595069563748522504046715736530132478868106229383985723055365083611966654955482122, 313463798321387969644923712244880141326092947101138065127532450237910585534005656959940689826869637664229745908653144673975690970527997291954250740924936165881964582272016165849989218625264048256931708904033306715563854259767816395, 19029390354890229254550222942161166277795317224360137301445057663234163551751474120878312652011993237363440268840817303633546671621284925732260787928291680106365577790811247264615502440167563800964100226189960448391955939396460197⟩⟩,
  ⟨bitsFrom 24 14022388, ⟨20958918639781485168123107025116028310706043547534293287159765647449023934077169820816296560729080927313001591504562906577349904989610096550893594906773401468109818603408602928006140400181086656918379052255902440803845226515557135, 15227573440810244376013750708765713199083592510401776797418772774565812820257827580072355725239157065773012481829813573656651352938715854825024656393733417323128847080418972216576833830492248770163817499489885069743933235939932447, 420309418643709067120461365936561188876877822194838813340570950413600224491761844541801452587542703741227462551632228662796284695430442046913940343752475875949141816838482683435008896823669102299358042557812651360529370171680736486⟩⟩]
set_option maxRecDepth 16384 in
theorem arith8 : arithmeticRow 421514897766152258485571577893227477857406926605724653908051741063494692959822329561426587416767565164315700067846291189855526524487872058787665054747843786184157226306430870250440754504446537382878122610009904727538663865039901949 1414237632729659681969584632054432394982172037570221545141614016107720919077497788813431265882210563845455967519434360483253230758875568959265924871788795259697128992236693013888791418160178123631935357523743510806001397 0 346081721441550851124030746769985370710875920937237920232734969832986817859933079880656024846172329096041678517637686005531444644401372229856701070749169348908647066600975972043905195864501937314187441909120667770218492676690504182 377540222895178378505144967853545822995609078126947778970443733169567619344632141867060679906874357599727759941646558752783418599489264584076877483486148102862360008143076902993223975077535703032027740405395889174834752919672754426 chunks8 = true := by decide +kernel

def chunks9 : List Chunk := [
  ⟨bitsFrom 44 10599778340774, ⟨32404913799337748867271853129587443297603386911770835699095155558275275179374998267069471106750127174070515153070739557268256463151650093019440992737359699351696623746978505868051082476715202036207794140926014335926170, 309516208184050552509448070031533000116830275942272351925586843001818250007075361973406694781749594790094903007155283244059364167781178545123093040196588697584289147093374591082811910349632222132233756556780623602612741, 290555851576344135511620294155141006897263408323062414202241173682857666943254733045331856870045306899435800341964503656512820118361565386369776713114090242738952642086826989959888480238609757574442373500430503374918024⟩⟩,
  ⟨bitsFrom 44 8444619702440, ⟨1247340823531098431319719780005731308819675030417121205467972761445100859484665636253946418173120765095383058598656934691738462930950356445888313449693742033499296840492961949740435079093850917841978194659116853954615142, 671025773544180186121541728008049187355689053394437905387989679212560131152280704539590535401493111044984795242465356643307556770334575522557949209728149339607801653611390219121841200336954964549880443375708544799299856, 48913837641482492987700537257789071285932136848690561752483646797322203547457461481890087885024672544396102067106298377204909768027624063582520909211444620587251600011628480599528617567453934147517529040586437048388661⟩⟩,
  ⟨bitsFrom 44 13969993910981, ⟨780784386955456228168352883251270266462057519269778936380010133083563111057253382230760570991014866246280672121656100608256756674501259541087396221878160579121754057042542271446209490939445637344669157937259810559377817, 864846609905634725918006431250561664068356254847827834750905753328735046948077902074475038245200176270834884192479978734732696863747387071497122896259537847768505456675038598385892373408820113007563834492415033426300635, 370262700739056546679074699898396002727198892613352605075636044172876079174499598385051651376402808349397951113205935324571038671209079444193052397539684089376099475606856951692730026736552697231652012064955740766492603⟩⟩,
  ⟨bitsFrom 44 4989422969984, ⟨570257444067399830506285635354933976776729127011564588887801906214764839539389757405329737931494865132307360765720141454785092974171471401797252473426059675413847870939363912058384541374761165099124279998660334334331148, 145339124333120387604323696435385771961346551178920978942943402608862013671008298910203898012162732579522148592209865559927665455042100777223340745035636551087068916081360255164575152896961680481657884283015519721648127, 721789375914872132277417751450768952074097385325563621988906467430816477658184943568296809036667700288254761511103329438747266020007159323976870737546786945911927505447322597632828643615598939787150160900077111613754762⟩⟩,
  ⟨bitsFrom 44 16488713374826, ⟨983632892513288279476766689962195605819751918215602109702478471872174379750001635342609593326986001546200773177347660573983621839688096764424520471302976557320250403977596036676760099246646810669630649900630322659006529, 1067540500168948988742158364871174530982621657327212779346170909954946635857104644317780813038892532915297523480759451109128742319913040714751372193059084270297086313402322855857268506380280328135299015311168987456428746, 498922137866080836388409139924488738169957787728671242780405005955163799756238280936205922405804728187240216186661754429440241467109375005564105025500409613388639493291020186920392275406354690080907523765342661867797817⟩⟩,
  ⟨bitsFrom 44 13394889034409, ⟨501800266479569129216702472014958366281728938937396939550213467698312602095781521563667295287171947423958497401253729324388140064009320221717451359392635979747488163438470536071176173835919156575368357745146399460602364, 1016557840327434007124121338869451410620270688104630212946913954558950606015262447223514672746726728842705047229100644417313418672566523197042347141109820541177252816542743357140648330688249772560565318357400085333484950, 405468779839457452624053465112095772803387058894517964213941417532447177698421672113938904333536372231103504772811366254222575042807552495531177456675270561576496390413270876801402770554871561021329572196380825823287810⟩⟩,
  ⟨bitsFrom 44 15020304481507, ⟨237884856980818908456282682529458174438138168414447166062336005347993320158549345873847842270332448190490627033394580216028646643919886617357952496979764022452024986433278099536481103208485101672262336549489361460103892, 1183792214972208777552018115172455897201004365145782582077719374546366072327398657669547115519147329282889552663941355897111900713133513503435106247219773401366178259534711779180721214453193483736104138754494729912828669, 65800482446780594793991117637452488324953420100062734055757798387398956053793427795355722845980094711160891038022565198620847635088675598375159570133620794331088766643890155595561103483978565530791654876817833328217297⟩⟩,
  ⟨bitsFrom 44 35961767460, ⟨224804026900233679656750233771531319121222548035356471873741080828807054868165695087282077921184353823481617427462444346719895679217169682230492790962667587643534551680345978770795073842625463772407984208496369893695400, 1284739783490108446438974941447321002688515955601033923290054963033996097973633790236422913353346460755597023753692378306278524785885726183385795448703375191659955278199525420242666268374792704899190944613853685242027661, 27723628557411990061467035925468228821542734071578683754285247538756065616726930002883620451818163388292154794650921798717790589749057376966398823996011333657807119789383886459095147599163446472075594661768241937975553⟩⟩,
  ⟨bitsFrom 44 11931678262354, ⟨639927676431501916882961562244560371230516976000117970629754388659031576565020531359067355966326806164591975026132415932529132955036028391468815530050334404351209214405821348859008919718127973719880481785867381435534003, 1207237871202261864588138171197940031295679258326027817908033954274595921729568308295586684912018816393136915868990266488161135491718922834246493619075162282285443840073901014928804366271736252361520200984799665491681839, 549418920709648439607170459240782820248036595672529047935839319952343563618479897250526798400247642236762806883101863125850481737039433390928633254136485583273676810526715927767182023435984878347351947036034610458219434⟩⟩,
  ⟨bitsFrom 44 5004541263647, ⟨1119484055744310820055686382007321042534092601391629159351101687793806222793189085911246223824517327166691742856997470098099905336583446236846687320569763335640810067851661588633060530764455228792145751672104071026810962, 534618903725311930267973962451823179369640247946824651004871504119690370647706598015780512008307210364646541434385331473144388804693571044805976137054883462774241262438318565567246592239027407859676849907715020422736586, 599114849023578024397665259200962030030687369500058552755999187914510089322540274300913931712870445964877723982826027845377688498364658654339224504991976895189925808309842318730129461283704092905820033553099216274860296⟩⟩,
  ⟨bitsFrom 44 13947914651421, ⟨560647954718332868871341419068133047015047660215848465553959371583857362601786330395086539628030276068756598319766424433472010134953786867530979752401078102931735084355179965154013787943503212640390718112120069668357624, 619623477015869901703068237859936933862456130722090213201177023703025784594536946525533243984438122386431783580459474411237359570897925142067109119029748698228725754544632642813500690967427220776942778999515965320706454, 443928705177090668192104111504502974708831310522169455265927078143453933126542088821436892495848084633735852787508544195016879008688541035319796961851973568373148883499333070165623033414676989085133947722295051878817725⟩⟩,
  ⟨bitsFrom 44 6001480564045, ⟨805307824686374629039199014913109599092775185061048393178665242232707463420986029716345470133909534020977481310603127160198898053403488975181588134937864142034302279062409394446471365714731550138529749524629559166594473, 874394457783893977667487237929653370986645866651330681212053247399424115766809419444996403636269883218994051864334630437627100867956421260402388814240713471457516604251319809359153602836420832569847128683051919190101619, 652611265339825500822385784573785302118591317074929306421596002919381241462233620865074113354138523885524216159911338416430299489017636249714430463512793006059189109432956485089427416848849677823731879468567332496627548⟩⟩,
  ⟨bitsFrom 44 1704283821904, ⟨534860757604792078171072139240775715180635644805190198071797856409909517586268742810227688550538832886699396579328155345770581348329730353418655606349583207959691784001230984902785032094951400294145180658076262219503972, 869892119403258005915920902441597430840796959885306839015482451035556665802672227191469713929770966041101945162638680302757376287227851649960572606026896250505063375111652586269018512400034176410440750353699479479396693, 294586711309391408388943096096464255614599349547591252055322636135358652347474118051006423234141525639683210131826051702615734955076867788250766562034658643440713593895488582778604824331942726508166531633761309691181951⟩⟩,
  ⟨bitsFrom 44 1180916805811, ⟨1321123535033867062409786706644198406635163592928216537522121493988042691938507132628734578297188314224871076157990157135756596942411477727959665771066529667528761948660513728743006429965464342502769274722533320676192497, 1368973082048943604354012780188837066264712030176625902197539652167318231338949994491172039398548941698423002285726884010794068771063520490136896032695255449632648817282173122690464110250297769755861586400133410843935209, 182579583774059547570884092935266675627779074005509394059589828305955056959652679390115807415372532862758316336812347498008452947142339983422101946193967930545973407204420921128260344610572449098599261642299106117819964⟩⟩,
  ⟨bitsFrom 44 11971983148367, ⟨716763463483425696381824170333450311578406202853883843788692778346238100286216457647059905223662344240213316322184212888992961308185797901398680329632740062996947215084847277977070355865309028467677046245065578384284405, 429930950661258964991054133030953871699055106034643189590291033619497058798698221572447533983519623316531162695325846849461817707702222932463980992318338677229506465205742732299404394646195087970237403767374917189028127, 1237124021062742397514098335419602261178542978034250481807500789206312116786339147826975479889012593206493303088146454948668557389953851099005234228958654180038154674469327033755388591712811541884505073150762244893789223⟩⟩,
  ⟨bitsFrom 44 8477340160034, ⟨1370852867366104877454229447928615996457324481051092273021757823080350484633478414896454520927758339779882857591804683484879869955709125490887190688313869742013455183639773998045189139402523095433628794218718316116452330, 1204929849774162988339241306422486192048986296993438826026193471405829650223356430058344630018050737179925577465358790791603404194995914687274551683007468093863161949901388968382891721531336934483245095136067340651256040, 181597891054455045211345370085049128712858816208129715616792448876887619309260943523029711934259979799767459062668947443338130904575557467943068971112961539197885075258729177719440901829191344083672487110634100214236172⟩⟩,
  ⟨bitsFrom 20 682048, ⟨244773448097394788048244910531072697554935279044913789626896506977562474782548193860394798815447543175764871772096415516147653711742526099942232181187830643814302501940492217970707623320834143187679516932247977789845904, 373706589715751381600273180827942542574210780671722396907973412431680139525221764702485068781735415493480413776683809017211551604320444418661098641725140365610762108314865410340669034763617325278689684124957849138417359, 517436552482646575434763220276196144308486658062567516384768448949259285839574849176286117109102699356037108271029507847686863867046328306478737119482903598244872347484716444536012253544788541285729128919097890129097034⟩⟩]
set_option maxRecDepth 16384 in
theorem arith9 : arithmeticRow 1414237632729659681969584632054432394982172037570221545141614016107720919077497788813431265882210563845455967519434360483253230758875568959265924871788795259697128992236693013888791418160178123631935357523743510806001397 141423763272965968196958463205443239498217203757022154514161401610772091907749778881343126588221056384545596745327234563086628586761962071190459698802226981655882716851906418377891116030400768357503174826095690300155969 265155425204649572062750172099231155262064511218581560303539361218319717955920360284197110117776140562776433291042738862030094158033998635053504398494848671967111962359432073734820700658450202727216821204400127409856853 1265506399876279955352249126381795706325271054386390108912902208109002295703974345148682014326415441098295417823762869025677580916015767293111942514205449917012660451722539344584171003781863184938491868163722920075850339 858033383482888907982520968796954192189056647214820043501605590971250415744341662870401006318108506477146913627817229995434925933457064062805805738132331968749849424801356304623766727018838473275170981982357643950857440 chunks9 = true := by decide +kernel

def chunks10 : List Chunk := [
  ⟨bitsFrom 44 10058055953614, ⟨60976277452082809167774853985884058571227360762898377432792580355743887627958530450130907927433166376029323197961377310243169934103080770695752447247246700275774769091409000116766072615909136924696662925581171560139793, 53579503545643210658823397795787341674312598562424418598986993076051724727275157003602620130306604228140724833030554538015191976455002374838877418959533724360925169394699950663227705163611583326150542622727320449599983, 89792441602011426918983459031385779495899867074626193564293288122289837220242879475937010344602686834568243265697656424841176645185539144113710368735933197090836559904740051801585415166712406821108887714371121518419609⟩⟩,
  ⟨bitsFrom 44 2576006978201, ⟨24887298208328151983930594680017357984674546996024813455570699587863996873366697772230737193536063121086355586687562617689896772260299471107241965711452173587551595988275465800480162274205263900627927375297294582903505, 36966571083162433819151277023458907777450537114200568093248103135799135960879182091063012159355348384227679987410398454309930020266901581368154262324101499069265499635767249641608731010977058405971333609442011422268408, 112356362775362595437950951170741780904537906998661998223612093393468036780957248784654774131272355316064916529014530998664236405051693761261962072494728633782451876941581282645400140166043498606818786143022222418591577⟩⟩,
  ⟨bitsFrom 44 3305750873899, ⟨134178156566333137142248640993573058140927560160630828558561388109801337611076937082581285091283827694496342357558466397033529142151882814634262719432184706426600975830948295817288328793254479621710322773024455058568420, 30993001278117571541052646126616303465022904673368680315349387549444589324518345799169869888301563537388808266026312297568808852885335447084294124240477273671263971248417590431900718769694688235029526026982923133886250, 76307344820536645511982442511675502549221822579868761700998867244867814785858381153458502574980416355221737148769345108188243020540736095205408033029882822092593200728816067950908285191633698325658487527359791615376996⟩⟩,
  ⟨bitsFrom 44 3406113907921, ⟨48150288228533811366914981210812750542460462645817766760990759903016436849806078375066606982565774954563803496095630542898503363383352492614620568399926064320018773939090533423396316368144522903340421276595151327698979, 6832161936476294919625195549351950380102800348717545950072092016676753607643813122533801785033775366189772457494480886092485493436542783410415409769290635507045231857631383504972026636450467693537148011371187782747252, 109699888147389976518097340009077613792825081661572200074292512808760524207086983833152664769156050790413897994725750808762713650862188895677067910504409513324230361804054211154364061486220639063945929115184705458091070⟩⟩,
  ⟨bitsFrom 44 4170618148910, ⟨108417753866979094956529164600223184655165891441161683536363343563932781696807346964178533253536519556977125719052982318276068434873247292698270733847621814365977096974296125416180320737928448860847072594019611212025408, 128444009019777497058370751665434882249842359489199553295886096620845905334146567590943226711699077311594461580335179471815059897316194067706477285535560090692191558944570782648497245005449337849595666261479606432913135, 14790468831981213384239936274340726350744668142739545661418387748742669114597356112184952731037027796747077884271009358482849453617095003661259650639287703258553464016046347280880495094914873641833283788555015643404697⟩⟩,
  ⟨bitsFrom 44 8062199902421, ⟨73996247699158193446305376652794576509055234990030849485287947233277018158663189702227235817892447034073923848924043757336495261813428193251427870527017370578648799033342511474960123240702732742191662588072252767178392, 63817482159285540726773779161776892840287738942518132856147848223830785707670987694393536819847635158465497159230003168802880006902268649866289458653168295237594073347402072564647865674521115915512735513610814224452935, 45564140865874079221304394292767590004165305836969133693387901013493540288964319152967464774285796107163219120672288090733550699115477594364644170211158277313491055506748284399833957717592195202500550687989518754598637⟩⟩,
  ⟨bitsFrom 44 8782091524788, ⟨120472449793988420565733264481489404250785828517741903658375185414432065482786459759227219436933088946958657071254287251614770308789315463595391051594910798523861176321896436609638278719736470515529350068825365182311742, 88025745110979204757485353668972679901311056817813018934614512554831376583243651707025105093038069555308826498350420973567282338148753477897949093961477388600682727656490840490904049654520888962025062636306259827347527, 83000940610185512519898667334540094362017681870405878947927415455668641418292968702299493656782370941738003406293760898468949607673162597281371214703296738659259515943474863204146620429310810500181401798853699090757007⟩⟩,
  ⟨bitsFrom 44 1044794518023, ⟨118374052295442771550792742730754871542989689259557074518300018843414960396700279419771732570030931041311000347687596799636434891876255576499401598092787470471040031385542328732235916986706690998604001256098253794489553, 66469841982342790381039847874185236951909749008328898124224881194499587754506644125552243296700848109293885594342875693884456310466563613477182760510692807286492045620682834954695477738983777052307454052689684943887275, 20276118611352882790826388530734174402515375500174583972772420303761772579394399215247861393871810431029846757768657927046723606100786647352875072818404456112027120615895455827993773219371668663675895167593623285675399⟩⟩,
  ⟨bitsFrom 44 3097626947399, ⟨131091688102620920517412474079859038675014111754026849158150387553807740279146852529279627289705118097882602410100274304558991482248994673658816004824699140125941749918664792689407483429284223058741414515172131747059989, 99411899571980037440907642420365521471923902481408552576211822482537234566261018013083738651542420280100642750343082835195643364022878545883211441754446821651585248120358695041032379439698993179519752866201742748483296, 38281036149117959753620951382033440674267645622101168042057692553837267043844636676321485383594798416484214244734231871782004712304229396384646717055563364700206848406967336305033253542802980170478116521590477025625952⟩⟩,
  ⟨bitsFrom 44 4425230704915, ⟨70774218482328888428467747497927742939353552446491111881370602877231628880653598431763153475038031094887281819583974285642440015906887334396953760373877905720147435711170124286735046544514630005908729508252355087947815, 45107130963492948611399986386049941720513414172380892295015118044606296986422084232138174128032292049355311558985871649177565267656359612035114999724541174075327134017872824819347999491597528185336353800651435240832771, 48345572368322825925674150225208703514443858108610573546533381588543665360344425550092354937403596161899133842822805811098165642989334669083296346084106215958886614078924377323940326484534975861292151346533499795148041⟩⟩,
  ⟨bitsFrom 44 2992197622274, ⟨37827511936190769817476516839110571416947175182772248327819966638153968894926512248998746068708883525665805956225374756968783862342713031380631740592882500369129829929853348371768999687487063050000796999580389152743247, 39791581561371143261034530609046245833013666287859252331916414892373774237287185076876655639757687497801369436342452612938469883633410292030458005645697765757520086364768651023241953634900780703918823879047696490272667, 139203928854136416699340890314308211478567257530781363958805271485366567955484047956456100484029999678472970999241076350792117844179817934096877395548978539295091916830703092140806979444168762904679602092496647972301901⟩⟩,
  ⟨bitsFrom 44 4348288926953, ⟨110682790817023781813798321738858003053694734990132039435873062708705112677719236583062821878194213098947388823201558625644802246649642358039599966243409313498549370553838044488619424598104457881104831276984162495565801, 87739990361839961411179263211524612925175570498181342981707381554443832625419354643421451664803260879351456727513332306140906570670817616911865759818099464846687033167834453452300673909274899975198678133815395416627986, 95414806152566751388201927037186346170484906956107228272459918770969718191275391350954951341189065902480019686442017891557959504950526157585675869208409175583262883540348848887938923350102130237128062729097329379029296⟩⟩,
  ⟨bitsFrom 44 16081673354634, ⟨55947745781275108791266317427747384708940662854328598289420099198625337021994119168071845577928575602862350858857047879796452666748528867796244305662622913107179473616198003328667875337927108463125745226834232472299113, 116178878840615166277184820790974542166383735987940953370450929226642890209837118850425541430802562376699201626571038663021491938857591057922125115484846671193960462379856840363713135726803132386489525705924952101672333, 13726342760762371748934248928604807195633224868241355485035843310607244511990777063284583079686499326381595422850877907865469177910579488908333072451840885001996995822452963709001420111050044076766496885034444823074262⟩⟩,
  ⟨bitsFrom 44 11247392502953, ⟨92399732686552221392545587744855192062568509081822265300602877271905745043045003318683763789140039241806505941104969268884768365918903512983623747010306070176607733953919407053814970996556218064285129424611752565362548, 25211205675875547516066197485705280571004355355281991926773989261468252702669385689491684953204654183047295842198954603451958580636064915335256201945632387962820443058479399352711020194098835500515891360524209541338655, 6663538920850724628495188413556038808163344892673717120704343354997144542817827405235432012231250419153391895652109949749601684978065940055387041439552391105731327371647955878459445684735468909333271549769022407776848⟩⟩,
  ⟨bitsFrom 44 17106391191498, ⟨10567321331368151319440954622575576906056678024023834443878068999296085098196490902618742580571139020041798403019774660519472678004314345801794521348767807653216800644774500363084439530100217061047264608203935290549842, 29840168563070533387945677420029236229021861155443836109202815985911006416913786206615169984101339467347385981070852558331600733950352234387031471587202620960129326098525448981021971258077388648647576435064927792777299, 78437583279622734227147293154884308714265212857362133868673289139290681172689807702831322286075807674835569639709185744535310900966619295122834562056693416168272777261216195751474730048825806853845442254811547117113666⟩⟩,
  ⟨bitsFrom 32 1358165516, ⟨18865838920118330934659858245545673416802434151844590417569817360293043552501802172258094924798723723652350761830134498215015625498985649086602453156145925547374289377673695386824218677062260211293559004532500019343043, 115184332887772320341303471077157621642049787006661968507095473004415036403977702720825716446988049072562509770999976909009172813813955578868377689221090145156141123156377591647448326405935408998672002651937291861165989, 22843045864733064345306856892565834235308185284487780181719437784308558898791934499517001196570740468126029726628974402203606775509820074995292592027681680385566538697172224549757006217426448644819833472992045913874749⟩⟩]
set_option maxRecDepth 16384 in
theorem arith10 : arithmeticRow 141423763272965968196958463205443239498217203757022154514161401610772091907749778881343126588221056384545596745327234563086628586761962071190459698802226981655882716851906418377891116030400768357503174826095690300155969 32295062317797330540485614329545195048810005424627339059314297533773630462693742434855316428164316050572087161081560296150796258745373545797925451821491750850963600563494685444612872362320851806438562945299981 13963616646862794151970922752842635852486979722309731337090781944488816479187205939300185188064221547997049758126237506231515927822378320222190173148816496367947439506850861607609503558393061805135218706614776384797619 56256157831517329666595537653916465537889850103388986835234022988340418822227706424789311597282410804242237656209668318852000366321931105586121174554007751081729333979766912532567572694053631629779647992810266765716912 90811182047163121941388342917310911249016521021674168219968757093153993630787096994967833974572639910692684532935465753369441385536613695244877120223574122464185841305634504532103354879192365931490030690253023860273385 chunks10 = true := by decide +kernel

def chunks11 : List Chunk := [
  ⟨bitsFrom 44 6828145198952, ⟨6645067673059774998154747497619238084265077556316933689306907366954825816379710627264638951876740432253815554826822530404974534793010615873749885677967176764045607278814463950760088270231866923548733804295316, 7867213328920350018941566028171713126857556766315131589477264092108954886560287595202566833738754258141164661985069602808553177933066004722227686632176136745151172625586536641128408073644728533642682356655702, 7375248337815120116805413833162849056764748339591820892707844651430524660238221615387120205211329536584882228612501002434739220261970982584327145892676246459251298035579620019080262286249608639853156657715727⟩⟩,
  ⟨bitsFrom 44 5833172355641, ⟨12255654233154857825701462570100587868886930665935040694918100093369271995026177543300090706614538513763113512865994628395468841205407632545254640478346826487648497435908824002929030078062483255053237648741330, 429748149846434970387922105525940032528977758386299228101103521813157963254251096237521046736153928271887503157430780178827981583897399831086806947281029026351554930814171178512660704908133172331591887390541, 6772612734612191420592099774836795403696432435702459766822246758581094588860615063662606275386706253289304783963137182670358536823456410101528825079098433997492990162030901559678243204028392030649601023919644⟩⟩,
  ⟨bitsFrom 44 857011356334, ⟨29880689248524916249953624682246119405891090852495323173385336049013059956232584080713592637473013390138265458430641132271246137393527487898999601477030436831861596386810619797107114300415478776299794360489948, 5478114388663922252876879409633664081539614328389035214440154416010389362268343091442999719822021181909874057838857510971142376536132339187908611554715621929321212380673280338482057256873083478606279035379005, 30541511364440263432996020311365798198519367334778170016694409653933005096556206267552806286571384683793909096956442244190441873331916984893377898044778546834770388189874173869110696511084266466231063749770338⟩⟩,
  ⟨bitsFrom 44 7163750175948, ⟨27981913980037021233107993564189674270223651480633207132275751213799061058733875208475279448767516608103597587228021664991420237506507073054955800442337929000442529865683910923391390439311290848388924149386222, 8817766986760429138125308917394884434891631172394869221812523088470958911809120912380420861092321590303216212075741585870394441177541056209085849730664887147025441231344826347077462215632568343724219508777334, 2862448386143380230786686174521127902336844864814231350068242042266959073639576735530299075262309900173908944151112089594382879340323778265270431767778675317784922814641199659353515920187737481356950698301869⟩⟩,
  ⟨bitsFrom 44 1054706918043, ⟨910283354551233197865943991671035576587288311995918068126952904401279657185580457813592290458648238591018846528740659102211235901785542023660425319361723373552972190247163610604815834237969503230975266789057, 20135823266482697184315602754602999494507450086421352361807407358690346615300521763484952719703703127940331985188897634593980191093778871011962801019698788666018820518191200439677233980255812298557792307289698, 29947408475478064012866707827957657750771363814234299173270410437164046219700249395957272603443033058459838360453991145900700263997810042640598274659505727491744186272417482607199665172529740491053286542143350⟩⟩,
  ⟨bitsFrom 44 11477935317522, ⟨9223984296279112326309566180941142180931684037421257756245960344032464501670867557935145171061416478358476719726000487959854883102058381058557904953923932705954321675929675225236795719360498908467729091683020, 21574929977840626287872444830102319334942060253685202351946045952839523768858381628156115291055482990437664459743636760521442596437106066271385282175782264524605759625451358954869221656320464735395640434928148, 15231286349777184217368518962702970619491145698033669506611925768999693049561312340929570330573455323852762535847245576743668460158616029357451765079700950206555941626666452853297368938532091564682394479862605⟩⟩,
  ⟨bitsFrom 44 13979069180399, ⟨15068905939416565356519563879499054616687702520065053050935304444443796017492722586353590784805314222920193527689867521443108430084059839226571691891431055539500315504102709339631396867150180666290995640358693, 20212250726371127295008880066790236066815641541044376093436031813024588662945983618620532510693720385762627341570757114303687639354144768947146506465494638561090048255791522102792216709941737745660617245311117, 23886575747303969682747733861637997264052478757851223433218897225353207302258473763957474258321414950010545249814077844168669150757174613933499029578930213718717628794504902751886054498777133017337010978197804⟩⟩,
  ⟨bitsFrom 44 3326726591795, ⟨4539330728514609355622991703518963225490133673597367294378332488874712112628566298636843537198345788482449215170914642882159778534249172216296724604142848053941615717089205769152398444455083847206820469359486, 21086919306037573771713126955053472191352176515525654718888148903171199464848497888852219714479149067175115519062366041699465242896174590129316327057608826232918541892181663650038850520402665651647833134885645, 23383733150864370603779007796035127395855506391163322016054729169742408057843245633058357382124308531432646936099320004930294668292726109695966922980602358004019756612715332644155317247793406041861750603669117⟩⟩,
  ⟨bitsFrom 44 9643544422233, ⟨7958961015372571753963935171524850252870374894824412269329914856046412580012791782086818271565383093556999254293941306177768914860851448003701471530217740785760465778060805151684115982227399731600685722355000, 22603257794976687081842999977055893043871017343608167850808149774704925649501027829318855626285817883142766678994637989632995642302534624894981731572902220825683920302508491922635654079998847802904683947803003, 3929295980673871488251893366311644951408831803008389674726011714994181049353124394922243043067268885502373367026450355683178189085133719271512246694985725311554760510660533701707895840561869251444682348887029⟩⟩,
  ⟨bitsFrom 44 14595460329327, ⟨1204350386109634373276924207438756498019158941138243733515949110024893692231719223241405105056990677411478330309125264587217529564199182334541281655279457741374449774116100523740178086865930725873767940664043, 24351757507842356500385483954181114019710060859274612029163329786675231368449927494968733552946517283021833046935939565284278884657156455857147002072243417040535787891870010959608363289681358076800754316743851, 30070887866395530932732829779377465064474106306893157071059041636166332519711233295747181600762293124689461561051830837298713062966023500196348096840861199790703627783499676145939391665266651128544686271192518⟩⟩,
  ⟨bitsFrom 44 16101394585660, ⟨30480103725334032938063152173485305063668449766103417756333263066376479596324064526987882861659772954487484636987151748969094585644048535687158148346221693948983916248224624639657689487960343300790020475334965, 29848108725169697556299928684589293733457917227839791324200818249592185266009019490198338013612018664083778089862485302284589857404106082743507051928668314883876551370581640037601454560552164881815684926610046, 30480221872118374569855993202704370399144074923386882339825928146484772756901388875047252476031855366403806732824357135169509234366160847910378091550809465328581601703333162369726466897695326692703430991481971⟩⟩,
  ⟨bitsFrom 44 5506271444047, ⟨30413352314817031769951415501377355981089719745076537469101222893279018208282988508573572612402226921244758693793952800924511633788595047068100371824464900261151320926199873604603544897192328030562042775825044, 21034935039599236656864203151434431791966294910651868955413161167116769325474611182202089834361971409541891500355059778351855977633724267500488156563066384101231974813788605476399602659074017257703265511820324, 2992494596949222948033823819527184652648811618925121682932076086611597734072257193307205065636455673710324500726122216113523729463720037927158836822594012067044458874815293085965467373687508591041322886440834⟩⟩,
  ⟨bitsFrom 44 12134727790722, ⟨31338967802358072777822505798876775774793167983489866849358552260105980336289388796763186772296164426243518746800137917747976490915205514546713176886670519788446867843085899806818897831068826394234274920576996, 30193277103439826546313807338733048898805026159094139667224035133000047431822896049019309756066254290263931590150839369333744317428260932158403714671676259354980604981485149946537850681283174490063869586031887, 29578327242025816266508012064504538850296388480722096561252662253294914251969009482612209369358565844286021823782753068878826306014006829731446735698990677152448618584888716946560139484592560443987128649546243⟩⟩,
  ⟨bitsFrom 44 6004020056291, ⟨8218002481172316988439054256025417899157193065510218679610403774097499268317467569998927354367207428538413560827891380500855814438378321609926045800150976521683724225971166053872311516355106450073356225178797, 14391306507072746384573498509929855318080377486432377048738643421006123720505087178144223134858282825238582135628383623160036011348008237371775268894194589355823010878596858521966963530402791830574423276919652, 28302842371309151186803169811842279823168468011054680600755454059028556132216828446466414665279166342414759936420484923418436239400254785938112641178322034463979961682525777878803413375298964822396359776861067⟩⟩,
  ⟨bitsFrom 44 9104154760899, ⟨29237194252847279762747329995552920015454944217121728733164737512419103958649370783710873643143148327645273276990921225488366916070642163636565997116895692213999615227173771732010091782988502958912353581337919, 22508851045814728392736758320482553114708109244759238324533479763402782436094258151821312007462772808410552049863081443431381029628971740378202156731046195266620051544401213237705646076619606985534628358705524, 11539843481690234411738539384328234343684531199196598140675385971102492181794907831339087495805407214449176715441912442758917329366321749900311712508952077931625714264141924777314530270544718043527169371735215⟩⟩,
  ⟨bitsFrom 18 190084, ⟨2301337361986681948436921089221982397040283811619599134619374167847606328742358212251110899991885721001683160225626147210955728717509521654809244714728376837656813309737824701755873771370843599018600923384471, 2852226547495537951635296363746365100175020705565849334397669114993127739219721323556178973412147710196690480372285539920614470809662861919130129404875710378500503970895510008028445921552488800298007096977169, 7134877354438518275244264386428347921503936535231888869823441159750076040348806654246590140314075629015348400593952110401657025764709730181120329847419969039398857014463124421487692681185120068402279714619348⟩⟩]
set_option maxRecDepth 16384 in
theorem arith11 : arithmeticRow 32295062317797330540485614329545195048810005424627339059314297533773630462693742434855316428164316050572087161081560296150796258745373545797925451821491750850963600563494685444612872362320851806438562945299981 1740879861883312519027848327828429467350008378234453078503277318407289658923709904310027299238009597896171843829935615675891007357585699178822962216904564997211802042641833675374332459304360594866799830661 24958140324307673122882587247966764183932466020569067070401855564166515637986920095982833409388631137379850214653635434170994606122540382260652642535072091092060581972793404137480860042000556453359759817835202 25221371220330371859028974529793946515184644913227835975024281476897441558601829429042631377244858001822016091581767278132837043964694950179453845580640285060542129654375133814194591838612237116142263811649175 4654589618631933793946867560170576894564215584602851088800164494885720457261415189950452370158851302565163894085120728096991326059871704293793642214573914131191859449167825179667383839961513660658473265750604 chunks11 = true := by decide +kernel

def chunks12 : List Chunk := [
  ⟨bitsFrom 44 5278044988895, ⟨1659511740996762782072252334159303029140101400247389937033002122100642502142100354462060075587297553250350771398349872820647754201653592551952399956529768378669739451909786557564424770297344971340006915553, 1457913426713673748071784484352943697014867920955719612261637255250570099415299041799924472770318827636973760328839998762317933840799210796895663453371582435742995390564024793789687507310168416671157631551, 437160985749173995209562807287835838189307071995531172716195619260763054890162206454125921560073648474837970656276001262194492859081897349200277300335292885691389479708648241802192295067127683147664596654⟩⟩,
  ⟨bitsFrom 44 5897597700141, ⟨1024042855887030982326174677416591211255388023989180823034189213252601132425642400856117148473976019151834160647441962201930230467579338140810688645244894097397375948489983516592949727777678547434039037662, 1089165862489267218255157026441994645067228940450722637662167413742864421986895197120999534277959556411769711109245003043112967836835909421560831620684735260149928749491709641075836076010155697359397645891, 1605138805890439241960365341112435945642886376098051521546163646105796989644512866790802904297704692335455427189014243242421256676747349390446342272423446932669324446244704530451916346504964632251494956043⟩⟩,
  ⟨bitsFrom 44 16311553839312, ⟨847463891013070886503314002327251542599109565304467442363582132130812727367846228715538598206321973587868757716268824236726533283836258010802841822741498183046464148578190051593365865005523854135872842890, 172142019344193664239393302459334853780961785646697955998054001045664483582048544504576095784761146975063452640118362674130479158333447370542019688571026404010481822654240817033813201369405442227927230002, 836691617581603702239869802291786145180573860269803490888641798536085834556151701625313517986084946775836686273597786005562252102793064635800881228897466882517668810333839144289447755991898693049643207410⟩⟩,
  ⟨bitsFrom 44 17234244118044, ⟨870084659412125551254276134570267660172218852623899992333076800660591873629128632680094491842404193737460718341042851856194919007440166679510981292556217896417174492202306213483840211784238921436603789232, 1260246893562750276131996828444630383041234800874616500775501418871381265692691698161759923708108977932182513775371333018411383194739159050677590461529909290672397638425328951645084807382678996697797558726, 211066901595853870233101149419734608460465188239236579728084726109309977138601273117054492455165238706764121699738195047770201078165932041629441885466164127680253426796001759362383910115849681695438213439⟩⟩,
  ⟨bitsFrom 44 13331187559854, ⟨627988507787417904268822644512058316208703576475973225833441085298860473662705981559578477634567447907841712034787611587015364435205764296999396658971555689482705184939386028225512256115060648824983914395, 1204379406224260227705135636618369406686632996945660666390923372359161156717975241127257266290874856185050850486417248166296297432116911559445112641689320218544180915290753135943663030241317906222341599333, 1094689199284716703245873613353246992236156831457947608454368267000311108088140443123743949214273360944262874840767112296144945454478570943738664868649540931958625006556622497768157638151502394564148668897⟩⟩,
  ⟨bitsFrom 44 16806423215191, ⟨769415138623950022535354701108123212816799506676172208574426877065418883599696304234790818752429899539896623979461443321680699909059472541635562542339882594678337792889789039659853116225053682510680056829, 671117142871085217260369797775455954888513627443274515201165618163984636806721340777917583190840743063258070355769116381792959956656037343360070278000146425157379272944091585038408641096596820781375035208, 1605779176178792974832483882908489592441903973868045120692373371789056588427146297137128841016405667340440253249124588523372476468969553997901060146916613866515131305924651515470552115230306116042039823314⟩⟩,
  ⟨bitsFrom 44 4051210591514, ⟨997283963018975692916688012645011632834807834016304717661440221760089250331131859172541722519821602404187817377348372431474233217300998390147720556306966822727576558772307752918842953101345503134839561214, 1587836300692521857104251099251925479063243447190278865828128690533695379347032544786477489227193748935436901442029383006485947343191532848565677023275344754200553310643031774442076296375067123116095825559, 1553904499416950042283822121946873676816967691015061298288489129538174984807279010012963126673064950628757498618065020612764214924554904041443394797986689256774314270669728927503286542356112123068118261028⟩⟩,
  ⟨bitsFrom 44 17503669181702, ⟨614279239344416076318472468318385075336728275119691549371135511816781212848299662878520929454211120197323524998215169011878754091873759364292176361646740775244210535643952289071230907518780637882442910069, 940559292702375526451847673697899378443065441063533833294154280665990760801634578217572277789424326683037464634300629690707755114310805033407859882122419782348094089620814417563640745428175568360718067369, 23590046338727409974013776041535372034108846339900018540349168795567588671284161054757998644689641822788218805256080900504474082705519046787077299472771000492487421786416712202735905475269117045278382994⟩⟩,
  ⟨bitsFrom 44 12550080454491, ⟨880688585880801126515907659857531849867406630408843418801071010045448763769459641000812220066164387229343837976625412255414054361551146594760333474952552377819446828633563565034618304991354062253942005668, 878805682924177883791786305580282158971524013099140900648950591862661485144756101868836434428168517702274959435117200925081315504257819241072016610936625777090085797036410431767292786352799078121712398371, 940389325126534788357253584552340823911308767059705701781939498285246087717474294573138361436583840122154589483981388570171685748430275878495699020694709063143892720697974827140415705101730993304254578485⟩⟩,
  ⟨bitsFrom 44 9457566843882, ⟨1407135220969737551494726960256242873033292399607768446792379085507814647309872876257102752664506124015193366451262234272270260086130783907411854390501067011091061681784322288013311576123639210633683267703, 637965959514255349404356547029181226715267285798269364639098258181149986569029779769145093294055064330270111440395314198451351163815914591277821039707705725805691718548879425847659626276049766052835783267, 101913120361428348096139028895848171049926456520593831556358812790172536538414784202712878971398627499768375848321438913141346439062343934782706140257485862601852078576915110570521615658069141838508672207⟩⟩,
  ⟨bitsFrom 44 11838249158448, ⟨1241971768526401687307600273991125350205573260646121746670042058523151496265657743473394973456299512168041149227990964635619484109943714521324622422048772748730720834068402889421189728446580569203641187360, 908068662108567348500173192540986716087873571565179307344586964226426460561010699037185748404623152142314026276422341893643228489313662531295755953603097358419792708267839899950532048572688751947210068270, 510507023722701002375828266463990244690969333054378253920923087401946956846040063951139397364305751704948040469251090761898916986756046100209562529324088014794888792692258863512781170577514695231703214619⟩⟩,
  ⟨bitsFrom 44 10876874006618, ⟨128541592115691761653695076181656792094199945146934307105475771537277456722702333588234311952648973902033084730194234834152680567875753531275471547117702750913276433106043494583364653040354187380572696710, 1384399796669558548374866707643369410501784994081890920390168310997550471509922394660692000626186846880083326741942425163377315161225883767331774823606844989683895239906523964787114352086280704720029867800, 68083818521935469810049764096489135875294600305002821983893143584062069437416665501253957907184045529086553065664164255573740855826886019554380383627804486274852144754224837886758356688225905891768119774⟩⟩,
  ⟨bitsFrom 44 4267315603832, ⟨1003152377633420870315716788811928643826375694438621044731688731634929579426207579896640204372587614545472423991959837749149030045821620279702385927266367811579596989503164685202454632863355290754103878006, 171018963420471524143994803340642925284281126445324161634241258250347287090004804274205569574598668411485984467559536546425176924715777397528209623652895388504556286867774033145243160632571441351406946401, 1216332636927577518948683992609194516860377413295774570194272785510735174644096036189059888156617619246945110142431179900629855842281967395305977374195926550513637106672356570062016045667169672777150968819⟩⟩,
  ⟨bitsFrom 44 7467608167716, ⟨728041465051985500753902580753097706531756948679246925473181766659442990956686672647288185387722667426861034392862093277387493811970384656892668312612852654884553780808453195185548103027668595563627225629, 1597448962401929134841066898846989588793471817228529528114874794212946478488082076161801954900970063106989272951793475339659933861182155026398717700722131156900649156519566736418330856735239964955591022577, 384298982825362182923495501046715802840640287658263452185159557919111910180665187471777764931720775863045883750352586981993749382478313061478072868075918831678358476635185724057075062254052671803936530683⟩⟩,
  ⟨bitsFrom 24 9205606, ⟨1044379162445597395730464020427109862330327101618150587817687326726577361601755302936720730657503001820440480773880297770864844647464427983372409719452144868989284848364460058892547599981948580384914878488, 1519567040203332487369771163294998972872437749642740826134723107857341998841960512239690143212649887383327567099005889588143461786080144882945363749044224732790057805832036626324935892373476678199722588320, 953148752460580151337914689208867764693596759018467573140255407838811885438202184140517669373836279126051929555161878428447121111078254829626546198470721406456691173839526979509358520015623112017564508130⟩⟩]
set_option maxRecDepth 16384 in
theorem arith12 : arithmeticRow 1740879861883312519027848327828429467350008378234453078503277318407289658923709904310027299238009597896171843829935615675891007357585699178822962216904564997211802042641833675374332459304360594866799830661 5931273733539414041722141015510035990824373599300956409227942571791488075778104291554066622642025780401905701463506218131019703896655371432954428189097890053309025879483145540449816887107024743 569219246317685359166659844170477636860420305447193986592402403580623730230734384970252660412039972395180684289677476557089586940719324908396707207606418608524861218849643551053091750059757106049195287300 1122496992639153785868750939846950128946554941137215805241955900321305939417190695580939083162626786646562465573582045652339945731533488119209097555410808473523431387450731600537863740953084902971157706699 65263359485765625745159050070807843654362933620174445811720245857967834587813093490489293777786657007155505589378483984613809911591416302736458823802249157941427529071741912338907177623609815833739760892 chunks12 = true := by decide +kernel

def chunks13 : List Chunk := [
  ⟨bitsFrom 44 1891841878601, ⟨5763695171240883534300567092064353000553563515457188506442486766220008503240580912532963395901372409501844815247144579557382793048195144651451129922705456063270845359633119558569211126610874664, 3404979722738316433753722543384445316856816716290538249462321802636888083877862498393302982865533751819486389137847777347697218814208124158189197998111472416509015929600478997348085619386854982, 5543185341495595443998245379656331938039747873880037034299094433685875715384006521098409869100275203023422414630591374485221440043121091790866766180049212736739085852418670740279028151021887488⟩⟩,
  ⟨bitsFrom 44 15248740696018, ⟨2003522865933499369604012011161238034143141934181900753941621398463518080142637898327728563456515100432958419171826128826076006292710006461824594891534522703907108237770149205816903594051913899, 634590073063075864566939963116969634538199373846198846753053515167170510906849562186626884861129308940869760291215725042468451528766516983918885933049941480221586550510006369720709877783509264, 2502738851706673740087023190259867976245543647430568376359549409210952474718267173200687226099587279035299060101433087181238018415812305656433909081503084761187794391672546801044039841552279534⟩⟩,
  ⟨bitsFrom 44 12877508603976, ⟨4988328588534295265838424831426899021314707928340841835547905811684203881273551727445971289958556342615221482581812316338288590242217685606308757286104251156849705364631867931916710134792261350, 3651471942796189093532661409686309525605507528495315109160921089617227495506561742360963126061926995867750494427018598959405232439248548594181990425379041914636635613785988223771714063391232088, 2351479278884489990572054879617388775855368559818723780025871439883534363258835805450395437505171868213448391115501076783361412403602653495334276877489794872726905288596468187472217814810307531⟩⟩,
  ⟨bitsFrom 44 3010609986711, ⟨4766771779494353211350493454323610838496492172889552270758087072931097321924366890477264860339816317387684675719370923644822157643502734787695405898834377135110479771197832791078206632698487208, 5627517160658386939714280539414052577924038295558448358081217778040371090848522581187317636967260859736892093246828471557267390770120283891664568397464030917387484832664473232962552723412878174, 3370079834742456001821209774294991761710665334180686074675593088077649586744040127077732518403724461124068083239591328759810412807142124789326977389914495114900602880292353451001537707505481813⟩⟩,
  ⟨bitsFrom 44 10000701485012, ⟨573633952534675892176787152786311439531234053940245544448568055588593133096822460893263294553003314525145472134677660257257483430058005161044767080066401584215108525614982408725934962966804007, 3957979410241079503265410096898519022962336608915077691764662963132012818846115076814415220048868247514900292884896171549912295197267376080573320004787939341532569747559868576453438538103267291, 4991273553427465762404846339870537988951529545869876380842950664133647628786758905429783532159307126882817403030578592808071638871427938479888070711251153041036384150221428892313774466455155960⟩⟩,
  ⟨bitsFrom 44 1298459984285, ⟨300171639360149900296836978005095355261761587840926331034230723726247239742632902031118862303528915772730536409255891214002764842877294238330816905885939096614573888603317598785241831502842237, 2369359172020075964118209832662036590958081026463105780946790908562394977165701303976336153435453359370480986761021116372637311874445201241257525085970944305814259441916346797515477648247526699, 3530803644925416928686676216981420555253280872193467498132277941419164011521690141033825797916360657995559099806946644971349949074117590311589187034440026370691606402166694534536726289026259970⟩⟩,
  ⟨bitsFrom 44 3049172482815, ⟨2956169007883848761457576499994424752688854961206179684114380085939952510198022084132529479048217814404333678222669009327180626931501924336474375950141166826104279761263798718917932306699484616, 934840335880754313607959530206969858414551408368485061989454684217935254819654526579175338508349982267012656736981746326316198670457577028514502490140573584142736493124929713146037562393836306, 5630421855978970785175053855142331944111478815370686322595284554812995632423776034974975172235326141231790508525396446618089636383184653085615785773666009717892620875877569186470833050711006048⟩⟩,
  ⟨bitsFrom 44 928956687509, ⟨322918511510821510029837550211795019634334885072035376668833305695892874869458930315808616288403414973082701437462034596006406466190425048935124172908862476656822892953641264721356345350513536, 719187355312292676729319459340080114651799831736339069610644227792034390570774005564812095509496748296468194244518049084591021384472111553010574929270097137977035886334431661537121417013147305, 5223443625425583396723383948238320668257331720372519503027901358577052352585218147377319184691678640051956571183100481587118766669028603486790348759421199194252836520637115462781691495819629098⟩⟩,
  ⟨bitsFrom 44 8187231552224, ⟨4752721255431832065257952952764793385309360267700843663714179063608479905460701936834075345905993575385880530929717726813465012665893086738164427587479615920011100558401006136472093732325358200, 3157620713375557985374701965579281277387937566951247760199289123799934676081991579413345276166448052535731364625542108150701627207808845214670439493141978366160672283078043307925304553813043374, 416191525706366654841550558706596858357919402458071320872456428402097296185601313193326283452376169134718344775084356433548313515264776619613231661356737862519581620989034051327825223453715611⟩⟩,
  ⟨bitsFrom 44 13781708499169, ⟨1035754968916236755807302192666857131364563792015138394451873834514753983830303581070243385158056705894355333186695894750281710808384885058233569089409013172766377418281595101258657510645015400, 4584535777848239241376014807068482351036855713829867694666172916924635015302437534568853381987333849756178239691473942458599982558616688860277726781192297817677674240894144103056197512299970027, 3648723934822435753417207469342553581577145951812989786330019794669815893865637119049031102201374488881537883670971440594990398897401969769399898403501583689683243143821301955022733072042943878⟩⟩,
  ⟨bitsFrom 44 4350594943142, ⟨4273277804841984771428504961332574538044321761187464646538936444477485154356648124475808193129069793915385885563162122514875724522536295087408644974441979466237538285048263521720692184321722063, 1392497421481346156580310993965685266158348840680064400212838655124929031684985725136705084772532644706120932961688069503485513032990760894603537700145431136562602366191598331604049820725085873, 952812352554460775684866403593625445547017767755521314228958651627844924390919294261920027697852856189049292382902100740557044095400281564100899526366530047282751622588670436418922743836625717⟩⟩,
  ⟨bitsFrom 44 7083863403049, ⟨2618636664214897426462287514499136934590765375251252651716743568433532380117975361320589854169662807075143055459002560604152425495836196970092116473952486571388093661833277822063282348692538293, 2689550987909151553275571925069611500876193724909941307616804501657655590533906888025264789468934281721931394880402519815372806088897657957932969313838865096165945395775668148607273180670419944, 1041761689894306593143392034267847010648176976633827121750294838775516913559267422411168700028536531369074290116214938855821511602214805545476128004355602796008152839673909798867099842578558242⟩⟩,
  ⟨bitsFrom 44 8413600091807, ⟨2237455512740522718756370280927607891222516457657721979343828997765245179431791322277434285527574711146486792728697732701826209441237750417920614606337378328496473576499758142163761887901311810, 1391917243756643331637015753899375424981165604416749879025667359891061038409077149625446821024777550060760597027238166829353060593163809359968147938651329389011060329817463113767070471246264301, 562723039664016826318898710173701852284566148076537229747897286165697008804280175416168898556465491993243959627313382493923110765377484131768353026546638022491910499455594295510056989260132836⟩⟩,
  ⟨bitsFrom 44 5357198644054, ⟨750119672039995909656250393408964123237351802902462410182580991793725133372564750523293049585771982443025142690962839152888868544440524035537595743491110587049982221782999649157877318134320537, 2794792696279430167804215762058327715477913299241613740171910567866726140770588103838698454882066973346969617138235104695155769079851128528913315517085442338563370287679817983186566763668165162, 150335114324338932246177074705579596738618204594078315190250374505358872925718036157782561489143441924619219860081153203424506914887736305085045917305175176982644653385507329405619599721944415⟩⟩,
  ⟨bitsFrom 5 16, ⟨418090967034790189493684222193129997372316400833898265610175324167733409322604485717598888175398407834384345622745867953661700062081359028747948981527936222856255499623757458329474816493941089, 4317194691430440176720278573198247861251801232027670722352971568382101697306772006543793026919836207870732014036092549303809423919461921388352089371901225555672092266107915919871477023388624801, 3597697081889874013056772854182555845903325399495988911135241013100055202788545766439114544654630107335072828766347659010331148105570896772614541000176368513874017245054032699547328871441933217⟩⟩]
set_option maxRecDepth 16384 in
theorem arith13 : arithmeticRow 5931273733539414041722141015510035990824373599300956409227942571791488075778104291554066622642025780401905701463506218131019703896655371432954428189097890053309025879483145540449816887107024743 9637984897026376151227224004169663589279879623047153276419051117134847687182289889201708502422827942675122504493386896472600419841722739224774415686899535803259400017367047553269970922193 735001302824745119405367326546684769604127154830960922088548558704026766887750879774781147576584492639665463880853858693242277296376386874018798743865291976707796774716209227196981363569010395 4982021715818102694127018942364512369576095303982663252106758923948135207028499232225674631153204426251960677091573676553281271607755965952755037333863049494414708976366998749991728921926695428 4654205740621690822576188092242836857200630064018234080368655758785385249770155651337602418919798091483834490690463363006666004396912727327997622052541656719539761176430982113086474092125971550 chunks13 = true := by decide +kernel

def chunks14 : List Chunk := [
  ⟨bitsFrom 44 164620190575, ⟨416525102983084575503355187843319828382006149931119485086491492411939205691321794495913368752491475710774019857492833613015924123926533861035603130207005411193243222810556876328614303099, 1271710149243148413082273732170284495703062285388334968205926181559368446715815540504178863653104658337393607578577963082068862636926704510864478111753235134563269517324229768942463615439, 3834729397793066196984100885387469963478453458820665681170209024668435620743538863967113759072202798681768013479143670406847446617787740471550577622112108396774134153070772873743713593441⟩⟩,
  ⟨bitsFrom 44 4859692431813, ⟨1162336987372162052207022167105718355303230036140774589780987187646817842115197163598213348695959095501052958645996559460409742347214320652663777822645242918946816829031503912354718376917, 970087821147001856884270756954214930763187596022085067197060839727487613589557635985317278374394851099140969983497245896799842734676471474600188046630821111480249745707777937979500651041, 7636695486380188738818804553492855823956408802834407853110567343860886898244280942583641124491620620124916637236156256975996776911658732004449991715046677826881302230408786327123007087763⟩⟩,
  ⟨bitsFrom 44 1069246336716, ⟨2234029632149297649243384631087134669239894502595780570900604564866703285356063293007467378565621966026823795730964626351001986520346115171923204924570140686490633774544425234712486944299, 7475133793013042128780022181996484378138718180752803699550817110449682498498768465343669840390743343174724240657555740637897630436790702516671358945507022287524871873633148618567431914599, 7755054755924269034526026857832833949787842708378189848213301037548612208312967807538824714915001044235631954665521615293377262513850508454316831538911906395983523850876701834880341547384⟩⟩,
  ⟨bitsFrom 44 16372817872287, ⟨8236717071518519098129422870424028716171307611169360308214612672288138186091058509808577832216807754339117519088937131586725763740617546043355349819080912865414428920917880616745337932583, 3716893723118116352211082053743136579546376382834902540231596661175205285777497304442826734208896103654464064246119956551733187920207279087530627535796010948726033668874099531587167482565, 6107415775016865013178164768872516851136548164317641684499862067297623710160535887469576863657463361291721287140867312147906959831794530145534920334617634865061646164038217711725984676245⟩⟩,
  ⟨bitsFrom 44 6542205756306, ⟨6821702763740735966214615536393889953700696131205150388651799714162808219509912946618641752322819740656769634595188469140021055027020883049744064538762753967258486874015781081341645967625, 7038934675196111038294851242139192013013462349447310026784515575385356363185932803425390959112957417937868061332208881707015336276597753529593410327287860709464371634812249753030069906262, 6126440568538453603330133569002902951095160998146500149355194795556539772627281969776934070373511687497294650057608678382824459731632545831227356254527152435681291265056966524788283374879⟩⟩,
  ⟨bitsFrom 44 3196856669811, ⟨982370787670765295408366572734030033730234591921332290667106496992240555198620211542770622285197378715217536451437394470266061400687508224674407858635061452807078949195978360601691943568, 8762919670325825314328750426044468138909524982245173864083822577046376887213137411122809203945931138080766719058697571651363170728831461322760712367212878959272004703491169796728130701465, 7058625806534848715662712736765116907017737598577867244215418531865722327371156003344896319702750062470039468671387690259037041885473280989268418533275838306861670926746629696385409791890⟩⟩,
  ⟨bitsFrom 44 16547100403861, ⟨1559005407013846819453674260820552566990922842192564522480183260577907854143880594855565330434300520349324215477927029593208633405906637444362380161411875861806100320747372231461320619865, 1527275162915609459144560133958639800545481336023122284624138626772243777642386894193571614476175519378195112294978748453353699152785736929402989619228739914135015354553811975295985141499, 753801308001457541272801099119095701957278380660787853469262321928112453128041750054366392162719607057276810787024649940204221350829411706013824850798377392919854180417149463983588760230⟩⟩,
  ⟨bitsFrom 44 8967480242057, ⟨4427298170863799811700618447263939788750416594510314534455540523968434878090313437428986558399633473919649886874637073972200064891570500642882632163764698435220351675158312489857913340045, 885525284162510510624212444513311513214703110830745094716829532758316189287875208404167838023928321935801974712869052329307488466477850600315135813399112380928546931361468764486891689332, 8238484131270874848042748867196044610115461954773605869623115048574090111249396033990381168767265469772293469901578190267819565850825807467552951531789477432479366211606278390755122648916⟩⟩,
  ⟨bitsFrom 44 10221728044981, ⟨473252638047660984424715461375280389276515511783750443023730685753460662300851933475770503261181754614736888197106036949565929200447110780879877666241632795019594526731127372286286199936, 6175753559465281392635825981372861526966036570870667690378359732603362950116202180917891985618347136880794689669194244463455144067614625657154923457284152433069964411190993374002589691841, 7540966678534547795021929632631821275530916625068098632043690701819175996687107169542044659549652646330148761256427400259046630732898034169771889351813316071454653440878845778858431416844⟩⟩,
  ⟨bitsFrom 44 7093318594217, ⟨175513759853263418945721412304556568307918990107146942733771101539642198677607994363373436486394802810404122395466085993385122444133517707656755120612779519152382024654466146249352625967, 4443447869618120613354905819069647816013239961049266751132877207729530639644887679528842877710262785589445779780772518387085847426630171076246584576404850066705452544560244625641831641168, 8757175129957029865541572465497239812896309157790410145577602939159797184453968705558172818796072319282298320937624946948920359007296557992726731998722420340778069981913416091854904419056⟩⟩,
  ⟨bitsFrom 44 13693670348195, ⟨7253572020361603667397245984647600784390089613470097141817593567932421134429239277906800731759767543998122805414774019129049872839966793755181764417536969536414713777636485298278554405587, 7566544573483432679582993813879643689219655938445501804004158064495718518039958889505563002850851012372747916121872063629270785641654765507340927596309731284638618177715270850070839225085, 9335409512886985766096308339974869187102875701011212201835117347572452868246319616896009364984210152776897356676411507809628117751851748886496796928731344651414089510591222346798781923556⟩⟩,
  ⟨bitsFrom 44 6214870240565, ⟨577608628155014181764515983468794248103514566329690248423479653674594530263783386026901441392692569106273360017360341903577744985271697612779998701462505869165607291010442519734074824276, 7868140778160118524485680717856929666529778210124269517370004764832869872151194494701653754901538032871475366194727611022596933231962671855989978668912423807585896507457226789918767826488, 2589268131645745356121727509734691464130838553502300458339781036477161516617825078640612071521447968841902552083991033738362539364917331159643272577569675043042549502059305927832115563073⟩⟩,
  ⟨bitsFrom 44 4549560421980, ⟨773049333793920551521082027869279741525499956316377251021746587602336347413690140403996602472655554944087522720473081632750794570518145005505510681510481053349609264702182818801737585627, 906431197231617707055763881547625697828947412850314307006459086590767850027999949174319424315353485573653786228688138927842423832082530588397929133044198918658622117612792119294553154888, 2588783225199011055403439804370686222830020190908045149022914604569575973061689821715041388113077931225617740643886628454104919803278138323645425311109461212216734679564795913900684154169⟩⟩,
  ⟨bitsFrom 23 7607976, ⟨8061760631169723594969296910224999801183600103742110088168027606554841251272098111318812899884915519065100283092083790763446700401413797529388661445159759132036061294947964616158782171602, 9602541280731393473549923652114039403375617209600976360107131642386029740032736641294985736192520600700034713695963768981450906858459639320958519879962949921437992086311222668830226038544, 5174298232923548783320173244891830118611974220989156836936909505213962399888317168260944852274785766382549221532157433906239375824943808289176802973551612847027269634774987710465126949908⟩⟩]
set_option maxRecDepth 16384 in
theorem arith14 : arithmeticRow 9637984897026376151227224004169663589279879623047153276419051117134847687182289889201708502422827942675122504493386896472600419841722739224774415686899535803259400017367047553269970922193 130885780304089728728776100118159483789365740788157342560089828107438730572465938262687337559351631781035206985758936650196074001825325543311680361834134616614117424790598138992297 0 2390833179058735024774986345710285920451044942308065916941800514900144501379493340286876705312076335876038774178930366779068940863737681414015684862432317330892181665263914094501607526701 4554003272359194584816519942238066481162121419791294896131561299265138291146576534597777620602335284035745574952541132658931761118192950338605003728570507468118283747289618455984472955379 chunks14 = true := by decide +kernel

def chunks15 : List Chunk := [
  ⟨bitsFrom 44 9709570088663, ⟨5504773581497952246743381467211169565543958717221311805258077924878843927023260945296907450658267674833829199454935657064315433747449291390911081054899896609573577572361332991139, 24287628553329459945816045749168833022305952631732422516960215045171991122573522988952600740680620796323442439857950404976558717641249648040814460415520609071103481759715339542740, 100965610280780480656669757795826948491318848077577849285453888710822864717033734952679138103269234250741702901723609829785161064119650172889732006838039772031952988846214308718664⟩⟩,
  ⟨bitsFrom 44 11962457474065, ⟨64654519295824236030103384771944313084609289725494889277305451257737854855327888681799628906017864891016524991683224441713689791973348271254832029525114445431338926809540060777254, 83960945060339525158277165005494420297400867290998478194346879292509817185042620018414454285829449200677880684439573740580646006063642889054418882011642818843396367393795437389382, 19903276100702568764138770281726859010363566903644070157163732243806910718990130337305180975861863757827388283569118608205586252657587154925636063530182245208494313790041600847644⟩⟩,
  ⟨bitsFrom 44 111954141474, ⟨55296267043842719757373679191105404321887212609249387392753917022867365866450888060602655776363483275626360203472814394838853098982172791522626880563657715854407442987409324995910, 35779420837197460893308532804268795602189727380674999355347571641640134926141869685280652397344700884131534371269398017508951625888569261287727971372469706892894789292498747996502, 10440253641483880166895210594802454750300939506061746835887816527849071371983182241842594045361582005520551300385988186441732513232365727490878131743558661978375069019827547563156⟩⟩,
  ⟨bitsFrom 44 8585394392385, ⟨101363869920985759633126412250617884491173882709071869513103153285130903992083256749586723467491239476446640413705277462479743455437909278293644725935690984911826029870308583828682, 32863395696695096927497608761428123502000543653662549465077552160653487819367168613087292776657068180661012345296994728687065019300108253183709006389150990170564593387220397845484, 112441531779944494776241930002591885853486192110014486603448457585306833788006057818007020792878191079757616432920617067851958243498795234170874695236409180480799364419453230317803⟩⟩,
  ⟨bitsFrom 44 16134266493503, ⟨66387591282053421062370157067851903367294385068243151956752707300410978665458012594575579980633462396359760424103978627236080633313580289869514161542903776203646490629340586397134, 39529480768065956198984738634387201097538149602085668628357901148788330870269930232145470325230815736093518083005031312326529677203697578777194082310372581043029610345143560362425, 29235028552488666919026265293236100007400860366638578540112658762828644667303778288588805596496668246215135147219600429785054477947753986026379021427246281051427510729885837129694⟩⟩,
  ⟨bitsFrom 44 5602069169733, ⟨18849195502439654930923515055300363475207051648031687040784191317045179389689193105006693222734856025691901874188532011362903457071820916192441742098538695601166752375224663460795, 2519102902009298069752719650106656086461718157270258952747385595910860189570455735119388436660112447875957095741223972914875161175653888079992292774652201607023525293509545016422, 92315264718449784277521877987755096801652661631350452883955750574614346476646998356484297136464767901206634390086346553171771230370688821025570293645839940530912424071628012791805⟩⟩,
  ⟨bitsFrom 44 1721393009588, ⟨39796299831781594982537115236740135234936725154811042575998653431827037986585948919147393057783951341425723623567062205808498531414087139924960277936561506756569298814815864382617, 116751267758623672491431882119275778360050373982920782200424336790709522501771194632104466918679958277049439852719107738780529055158182795607484081508978463087985546325427227828322, 77745711181163414958422818177034751136207088799832094391315130556944082829453535050585504002865840478550519488357279108379671805505626367836962939830991569628718651799842741224449⟩⟩,
  ⟨bitsFrom 44 6845564359421, ⟨112319777467817290407622755471604841289271058648234049452710394991239255838771921809467772163969095063989110199734530606497896509280689598025997361193214688025271879638659132242571, 101885208726316193448738181644460829164302144736096977124719617589999455103906814996337801413764856064573525057551982649835672745067134748521647613537265840579256833102834512181773, 116261929720710256791101136131877098850438498453081668948543809371699135882202479826297283105791429298559262183735692954622625766325530442608814742043433344434346596701268350237169⟩⟩,
  ⟨bitsFrom 44 16339236706262, ⟨21303428587064327754201461515048149911931823915924145457011664963162376992882983933246752129192589260529323865610692755558509822920776605811176966229431458883641497071893567495026, 53434064106292885383743166872087711072584699952307733074573778300083372284867218126358803502778591733007345144455125167595594112914712273280935583870992130234017830893465504106836, 13962323292385774202707915784791807551005058990785783275551257760277263895143744254437361902497143637668285489893426113136372109645771999241391126701468890647942391249894759039478⟩⟩,
  ⟨bitsFrom 44 9691755741789, ⟨85119167446227635511366208118871002816612712244612582393325185768383390600176343225039081429675450654554091827421812649243188950757992460337194230603747174647940689664062876323497, 66909119661557081187667021268107024631502044959975969916813305296372583864117405197333775586642680461671029899204539189152770200639592275889510786607520319659210130846517948014184, 109882177423711248806500902145133731197119056266686313364532655211990230680751247505971422400071901699906920371376019794606843942354777286020552464139771982084417915125063663778263⟩⟩,
  ⟨bitsFrom 44 17101749476174, ⟨110827240515418015648212903486987079469375783337683166106847230526052766600286201837099746471412142744173628586347285095534537691395724324912112474729205939596809958278539729434306, 79472044796588715341133948969097174771802561632595557909546141077759996742657947459964645980099659266358295746288760860971224724157421984771843143983164787493885686254107861721061, 936157396573135218116206737424988780166753208638242131354199755292608254102567166929736017003367036871134124037532552509206902772055364516465174329703730028846899840437283849358⟩⟩,
  ⟨bitsFrom 44 4128763970762, ⟨115372211665751453397501946539801086450845580829183304714379120443957150873224028989753344887972146895924845915282783878936773085131699596848235556637661685022283051659895436795260, 91345116190721220413592059444082429664536549631858883072813078143480071246650653138916943973670493520251514704810266645864125850857307587100520338780590877119786388597067170702191, 40820097641168127251920333938712925875849237894188883141011300113184229919857577120981495019841262118415491896162841392678304431518096381514106091668563728303358149742547218755173⟩⟩,
  ⟨bitsFrom 44 13024297061404, ⟨11903852306396297269070906967765144207305068744628799682537908461208542385206527531336504581426927946146139158654556273766581049610295854958095930534811737118628027280048903417100, 70216342323326902634419699792363325502170746180334490695116044409836946615726089537687070184816667704785053674680496696773978768513633444103113777911604293168634763077339440235623, 59589570821007461266530954145843637409974077392334704252089895082347138234945724863585485731658929574280603651242791589333056962376135312420571521363902149600168192889865375336357⟩⟩,
  ⟨bitsFrom 12 1396, ⟨78889206697908932001470794220532586191619374859113295663115765023878544499688088243304174802309526917130292442417433618277496433866342682064005258695930129247723190539071350817026, 72198111993528152651388829477146891272734409599073779997465056168106371231385637663979935716683084431618998435157944897185793050815603914398908081929610858737958784424083137374914, 74326447936928264961315348447954843945789239913252140047024392139235401673047459083015858274943844192354393997231435433117277991697865653090619469927104089442240430815274126419701⟩⟩]
set_option maxRecDepth 16384 in
theorem arith15 : arithmeticRow 130885780304089728728776100118159483789365740788157342560089828107438730572465938262687337559351631781035206985758936650196074001825325543311680361834134616614117424790598138992297 98262597825893189736318393482101714556580886477595602522589961041620668597947401098113616552444908263436426918197718799741330284998727282640296184147926838645370992242087544181 32666206463642468744815466582451071369346118838879705334169923204494586739102098175668649809264762089956052094536523514817676226116643493253111179285620424534782551414634936587136 65826409031228505707649427751605461750834804179556382955881674151155514880058735913121824148635233347731580946488471068093858304222736636276856547362108783235322809742729708526662 113584983213162041357670857182169562032944681963816930619326443390091189660061859868093579674417055237238520518893235848771876200435391419065891552998654204278594225936117986819948 chunks15 = true := by decide +kernel

def chunks16 : List Chunk := [
  ⟨bitsFrom 44 6020143584193, ⟨11368680229545401701263043649234941418123755314727312490940659620125352395265273996263037792538798278942535178374704653087697322926900520777284635141591420514208096942183565980, 48061365696466099361938341840335679438780441412856443056931971189603592300706286104590746492955436190289381951680494854438986110101963065474111733073602970492660153177902872743, 9637457121448460293225186280458563172119414780860474041303972443318979352393727788169202518243796674543023016230403630669073419312990354911573683749967229516189052122333273903⟩⟩,
  ⟨bitsFrom 44 7968586728324, ⟨29598766819152299300080723754958604847587477054492815524482589204370424430418385395914372887088366324173439718557549923753828499940275885949391200640705247025321997029516893722, 97993505169575601671882229868945007242583601043290915102391731302044367951166988622610057806374124262858784745348879510202568214768878156772641862624896224749773944013186977726, 46296164954971484631664686028571550761194645719346317513500792206485449876815950897914113884211046801529957118946941213802120696450243648895181594798169161772017728849543781878⟩⟩,
  ⟨bitsFrom 44 5802399055680, ⟨23975610038238621960903714161619174925507528665454651126104187305060708604147106119553085568890938663151712245853389223642823053410313469651843186030689416690675539323522188450, 69546213520914876378631933673865633082498827991990455687619268594804727244205972150014031219153481229618819622432858930416550451215057768464110816288449408794978044851059331674, 25488131605743938988978410199978121857422098334856111783328163519748703648170372578413522657347718356972697263461421442723165642384646745254412027952459782824779879073658720277⟩⟩,
  ⟨bitsFrom 44 7425205960982, ⟨25610198556243700519744601174112411919006037670694131924536687441957222323942719345199809164381508598267060671691443400497126864693892299556971201878493228275759769829326673471, 22784639704303441027489528042725038524407130150680005593176072624930822012493114376932751885038111029189247875554860334146366859066663578532739377568202132303901819595816573475, 44410108337708349331676779915469268386297721962455527800424998737565093812145582602959167705309919904663480956440600092817587358411035214739895883785794062489914930944745937461⟩⟩,
  ⟨bitsFrom 44 7297457382980, ⟨4793736200943881736979130727958989545802932428978935607923273059885092999502014339722178503711969716484823258102336079546295754814771232645345467473543153928068218420524117262, 13277406756147138820619729650995559398349271508428601145762485550446784294255965193047361228985759461244522197971940003243528872971535505213708857424685573536400379954464241894, 63483958885328950056012201641539036071253151551189378942307060542150390398569083738382018903433910283490109382394983621368729169434833343225469356426628953595046204887145647737⟩⟩,
  ⟨bitsFrom 44 10550606647687, ⟨69701668774692049555628737913877488588087300529962489846031681823611585519653339388596895685736143032952404528939174113639202066992464471638644163745700976401459701487812142917, 88277279906973047677181068141899814695443972675918547930855193525426414118620293763731440674860699900325438815577747960479830280722883039901289748039255925049712138511373423264, 78117875317564807323036764442054276823853860585507461624306084164714769348731894079928440909635233058392106790971527062977641056095386865762274497054798768065968941913747526451⟩⟩,
  ⟨bitsFrom 44 15277242366652, ⟨92926683857458558920991962630998022522645766071989359825371230490887286234937228773212971375030701780729557643802619838793127665661615882623054622994124207779826876588899532735, 20217903786632612669794253655429811801393686922749930279155570688456170258532155588230732999495153772755247220598361752696539303696015569919869954297052697187288695593826390070, 8070215796585835609640785652582045270857698096668228717024372038509148709569158616559744478406401923049591008298136238844758891943688549570529325186483181106194016511462711111⟩⟩,
  ⟨bitsFrom 44 3160053366387, ⟨85023209343320336263760052766477185217183099935869916050720705697944042413511377836024147197634155649135895527455882740031674183769317811419813549559587077580287003332454352811, 97155997653018566258852552620042370058935889500411489201605970308748072789142483931020486615259736402880043111540443437835693818238596501873196478902450356302773394735416732565, 43887834871731779105875416702521416547598030550359595613641763208745034595596597559700161179336976832161987863605384966232508491412427035306819805363500172612184097688543934300⟩⟩,
  ⟨bitsFrom 44 5626237381175, ⟨62615598290141997548361595548287276551928932527019385728817351337979181217065423780872586927484880640525525149607306552322814027316399864642114359900273578193738849442897356407, 27104665920937680232855169054384111614922505832401939028044101699036648148384891667569276126448066235223380327671160629934924555150403996653596487205139368827619038600256535231, 1198227446792914851797344411987513613186103332915691469796705781175157375798400603034648339581364454790680510379539779144149092651001059524935014269089750957419026852104038062⟩⟩,
  ⟨bitsFrom 44 5203637862055, ⟨20838676591758997495042226702726963257370184297477275689376564527673305099025044325694407952029633280669205612276982633356084439022203251630662707154257470329198335380007958206, 46452488994932851059789237299314023355994708738111128118411466944730003545960361673574092649423031667586531056612473005857914749556572996364356658805488289152073310440203169982, 40672604202457455335750380920573999236255928698696727750819569678720714960101392269179239751156289212154859303630177984322757706978923648303372005579957944495831938092735324324⟩⟩,
  ⟨bitsFrom 44 16221896373030, ⟨32692774457634128678806474108061292516985287043140697492463180193419332979784859441465929728979981456705373024607644541954015144922764348311467226557367031398867772313837259360, 67045710625276236077456689754150989699119172844341153142088201093913511522460161810820446459083839305233581715344854089127423939482280587695371200354900489889506181167273005843, 4756089256352235637017987623872153809943157041492498593773355586683945415804051663276205595346078437117319917466516003346188066575536642207104943376877514074777175921430451103⟩⟩,
  ⟨bitsFrom 44 12781796134446, ⟨91166970224711941474693508850884649078388541910923334364475902581697217562553410897706789327201027623039376001049895985446473812342301517425351127525593147149782650973829901615, 70976503683950176566487876218315673328131565512442088641397489583046710124228802308864999733526634803205323167534478481088504176962289902130832472820676273672398517243095108594, 91592814339161496292282530806008335661877358022467170487395661637295560890331454394374114145606859843841075448277650514229785306144416709424636106883614238160214438148856826676⟩⟩,
  ⟨bitsFrom 44 17060568990337, ⟨7755733226903826426101588233373377630876834258499651788416574263219147524797746850298669260552111103480860129719086570108537074721563902849290629077206565264351785825487696474, 84504480699901339771577325093909082589552349920656764399537270721871137202871324626271336789604543118618951733215140618482849758202188394589275604344058056743740180836057944690, 17443763530317102023133230059048144189806093452984170299703405773405953036478224697212279024856533192237221135847545414171264432664992553505593459507188336590158210545885679348⟩⟩,
  ⟨bitsFrom 5 22, ⟨59469917322631136699335675804883358151334475926745483895418989777680390116581626976532210147980219929618601444275131279299816065069699987552522331187076978856670453325897323754, 3523350211232498304164242225662153182267779770340035568719269675865537859110575571513278420395556871003940393859473857771105959480069419435654009758259332465593691677738406888, 14045263645119536004964135300457351303800668214766007920220676228754633324412805568853835657229223334183490369954958296346901470034339966072285074802385745452444873853314709984⟩⟩]
set_option maxRecDepth 16384 in
theorem arith16 : arithmeticRow 98262597825893189736318393482101714556580886477595602522589961041620668597947401098113616552444908263436426918197718799741330284998727282640296184147926838645370992242087544181 663936471796575606326475631635822395652573557281051368395878115146085598634779737149416224771716094614413119706875057485418960899609092414812417621847318746921741583207387191 51667875 52041913830125300306920570148135463153708086323491816280465254637884011108187407973771471986375170745872026129083998853120666800960220501563196206433841284428613018486207764244 55477895008520084966074441253860209236279873323628480108792858801885791515175128629626716097853896406099054363390013783823070368412062468858473096911260459146251774263789258015 chunks16 = true := by decide +kernel

def chunks17 : List Chunk := [
  ⟨bitsFrom 44 14497063363676, ⟨9827583605606970746798050620932783952268522587991108834044908480088606775500174205685211989408292260934785673097882865809861263826927536906540855390042530171474336595100848, 122352853792928690938774183400948989406222551091889647680243878543239851911324146398084823479477478526745689485231088733282164337376423912034457920695570457502540292099804004, 622777783734266697726532670438696163486331513392935243603481025257707417138136331749365314438487031618397208570494781372037563745579185148921231286965642112925303787921629618⟩⟩,
  ⟨bitsFrom 44 16260676231009, ⟨559426858542786932679595775897262080127074561064965279969803913699656530903933836948335323673521360619342320764246231216879024454931965307283408770433568820883585594475245871, 42504497970173779359351629346043647674800630891470654807771856638695659393406974783402119886596574490287705082978862068510330954739024496399325595769304010290970171734033292, 52679280471857932627424570930787762848076829074719708116036845792528945743676362168906112643055763135233918404887683857757399021184226772095650594796353151843466343660199935⟩⟩,
  ⟨bitsFrom 44 16948330538355, ⟨161232426655143705362994601271290782658951950337226669636627986080285278083357671676154950254601471371189884917343429755572985503400628783585002115539416534395651556045863664, 616309701986964355734029164511783972141613952913208688539332589305827632954311438888043860235237608915545983879104615032763033611858878274031946785378754408212813169620729695, 542344888389023352302352869011551514285183430098475204302329533942638071064219021653537814953746169497128277987564359476954792621103434025392179905501557217923532202295822996⟩⟩,
  ⟨bitsFrom 44 9741004997533, ⟨134038044927967579982161531104221560227083534205177560405873843846290426306808606087021134430631076106423288859213998731585680745312061319605537870036642088851396676621500454, 103885725068494452776352457748086473962956829344395198579642981249414092005650258394078069498058876268256438251227175424402220672303845636325875686211156063193354123374038329, 652248339003902134482195021601536871599271952283269092567886012474323972963475219174459788676872511834140516994608597980578300893089067798933400848653554328866669587892344781⟩⟩,
  ⟨bitsFrom 44 9090276638351, ⟨207026388632869574765196158425825624036811345203155772743803143720450123473519253904165620135178498204363420588576314109642375007779367073482079512738687418097253826605477509, 341338358606464914670531489833009081634494515432456638561573692668031035284895804972990914595850331592198888038225783871833495395963385432707691100299027071964448740456102265, 285015213065972336286432763443902731679706069784124317141558387491422832356482720433532678430737097388825865397014260719978778133002044719190646105039117714255865848010568939⟩⟩,
  ⟨bitsFrom 44 15648414023289, ⟨549555434458257661651263842372142712418809493731791499119010986514574640341893896961129478367871169281628363170443347351322486397461360631804440827781502819505873010439231231, 354621377686317616739105167541280754370082706889262372775344378361568531240019750326199430612259682938687993633713388996662583810484717108799715413438488511184913720192762819, 532731406106671636594662666610021272088864150371580462464358964173826629264646110230291801442998503742341596182676160729334662736460158816710397586342698139363429382995069557⟩⟩,
  ⟨bitsFrom 44 3594628038393, ⟨654864993140720083542840201034126960287550271470213260157337893013264110913134360167732268288675097565791760260391720192626259221220935542864265339839093746648077066134166460, 461739929595885584087354404189880954940742836519438629280849595117753292448430999035403170709162505045354848079092208724712371967793255601018243498115948570482770097846439919, 198778319889650230311658264852866587850046023407861619271774221693464025318587097270081731149158917975894994286572076410479106038010305015927155024885414578045962804787220196⟩⟩,
  ⟨bitsFrom 44 5686948640910, ⟨592584673838519311860643841739737307594030248776394273192876593279370111438654097841970051198088260747543730932847613502553344211122912083077071431596123263353546840091280655, 630562044181790230549995752917877226644804959728850910190886423110080238359646309153933476248475768402673540753274741766814673329881666844870921054997473086917401856528040412, 297891996551759169117129544181267850854863752313438714871962128034619183056671300176628184356374144459463957265270285585105828636063193778721003699300156962045354557816070897⟩⟩,
  ⟨bitsFrom 44 7679557187395, ⟨383531426164281594702740956183250184559934953948406066453671956852771946614850430140416385809008971949280472605533540392450295807109402323358488042177373137678680665319407321, 611702546495208325578791007740391254909303484021841630484770541373360318890477612447357182041766362470956106903646793409409746606817143500657746373085399933186090576172691200, 261920499865130357798061614808578990387168745097324852418640308170368382024921572046234572728487260683597282620425783528289611621657465696430748537324662697179678481331931357⟩⟩,
  ⟨bitsFrom 44 12875318702189, ⟨435075458050176703033131647299617900654476708947910164824048711180470517374267282760154251474213148482301001210387141500395947497453652666562369406343597160178450296665805584, 186844724811259229562756693124280876472108487054827395644902724909042324456922007596285536864107979480278522740393381521314222134786164919344552937395881848186218373717242757, 365164429906705357286626419570499091360954808385828295837297582666741637262657981900192130169855066377604012726626723193175850814625765136503623237260460102228789471514138090⟩⟩,
  ⟨bitsFrom 44 4994064185547, ⟨93743199879096779966227035742043572461103933541463741000784846940331248973085490909027442394525423821188445551590065712577831310276064609366489857726320664922046371339522786, 611100568121329424061098112976159086511156765153815039408905519520045925171819701542809200279227931487911811046968456911671622949320286080754968967061687624872814469436166388, 56895887357711608106371898192394957731654338878545845231054710030932050838829560546912479185515844437355120908089941294402250276156811137552907676437733044468196005510564959⟩⟩,
  ⟨bitsFrom 44 11501534734404, ⟨245476845747170579081731651923856564958413048465097228199276419221389845109863520783578026919197118133392802346719278796645339205800536133096695874848337006023953851001618660, 378473857165948845979038545072256536313582629214063661264228617810593047368680907214586151430846055021247443668703031151888422512322390096505400183489347987155180597068855609, 151221122999351768139918026885281232659592295178318639152737193005496045340617478752237773594232121655257795192451872072049691510324102892207343152356944476153959608356466087⟩⟩,
  ⟨bitsFrom 19 313270, ⟨601296905269654224522757610096141083663284126967583943888011580373753119464148194064805932129558795980489904238144015018931547319740539149446034209892721965967552798241647852, 32908803196429825195197832491129851352868509366717753196194339772228260048896623161239082529764927667657834454294408693573843446408468712256798525074479450708214287112862229, 158378205311563918708765045484015257133358054994065243479774193086001440102615743929588723388819027682668127620001133714921720645794632849204099319919174531560049992272407697⟩⟩]
set_option maxRecDepth 16384 in
theorem arith17 : arithmeticRow 663936471796575606326475631635822395652573557281051368395878115146085598634779737149416224771716094614413119706875057485418960899609092414812417621847318746921741583207387191 840325181015105665594865566919791254962947552085909914844230843652141444101295372756474917446159420367097134752993003124365206400988124394151572900540189475692922807 432089637211150645607636405177117867972560382689475640411012684111112703349374750792992830346991222467381394525763712089380442587300675483912831041917025246274015741134527722 367865190057905197769730238781296067771625872344591464714292734074255057922973136980013140471305321920957158493788846194123776181597518984360680179626021857621453204376524021 11349826244369763112021139729611296357390603050498596934128575053984296100870356844917895146417712004232055637412971455923063190819059021358702212235130284654800764519300865 chunks17 = true := by decide +kernel

def chunks18 : List Chunk := [
  ⟨bitsFrom 44 6201026075982, ⟨28316024661488493380737749655589299785394164613407652370790443428182883813268351096079000310430744272452737961784357169999206314551949803217344081279837951233767921, 581206372447566171498244725277437659645663178033346399324419536105340966649304297624580284945447134980232004667790265310309734407935610606018774094181660288466638031, 631434901342862654677771596582236525823744282027507282128617109255092025127801980914312109602507324620943349143402936492152205419384974719772248612600662701936227727⟩⟩,
  ⟨bitsFrom 44 3575022868879, ⟨2352959842173484487241637502870622603362688806286128258920751789687942596224212395345905086180936881012433145601393999736665727705003246789126285211936342137932730, 344765041125854641097405535123085089998773889074833386548212215917883028722085469901761384282154542232004598694194762249576166945102277084982505702959018387622319914, 51753776997559388058396276973506628727500789645494759397633607974075695780682507308109027176448675451098643778377949269238903580426816647457826207303239355120486799⟩⟩,
  ⟨bitsFrom 44 13360500672694, ⟨577292918858031463230391428211777674383053329072506075620087885747276844568311283559595096137598847160968033518697774103046181770795016377317503906116943923676920646, 682737166223348731985778674041475332809408937231668055813239871927762260157994345874034813710239591719825680889481829033404716117198806256446821595442188425578606529, 541860126241225716880728923142712760207986211803228920554756787645036653752247199157377605968312837783509536772671170780177179250305395604732601653151068812095459329⟩⟩,
  ⟨bitsFrom 44 1078168705964, ⟨640363564716304112740527614600873294959976388406348839771876526887501673426874188143617754592514610621076238472834294453597221069111392319664030562962662545220654989, 393023926365749828121593078412362956170833371257159401031400240822581464534232426882410214933504426313146392366087560584863199853989282104290155468768474591366059517, 581133053854373380600274091155164337855861063848570930302665755009802875919423650035679416483279991154050732535451161105834902739161979488365654583755304049622065266⟩⟩,
  ⟨bitsFrom 44 7340340305008, ⟨225632007963242671328880163196278954859950870040657035659296525474436552451149323058489245215293312825103935253585114302776174277718334144589878960370715657410159761, 240488278341967320873519835896764708169301163517080627999321460923282001475771425341658040334564540892775295025058474497214173567768619074553186335675300726568353976, 581063381026191446839799016362273252003513852260539736234942840611420768377558880965680607854277151313194697967248188864480630699606597310201591893250345483037536404⟩⟩,
  ⟨bitsFrom 44 2938037936494, ⟨682553582272197236941106992259923556407271116022485178710389377520491570033425751624970907549994529705677495242425505970648613144575385476542991425272419924890074022, 432777157610216885483318380208891494342843419403741374065783028499787554982756888579003070134268887953876434854054134385076266728992178196830874553376342630424458126, 705533392516706192885740081285695745706173816020133433683868346643479289904873264278257911805804446380491949272533542526187541671459283260018265204828226292547165330⟩⟩,
  ⟨bitsFrom 44 2888778392303, ⟨213213248290189269632821778883786316942673915933506885884807345453886241723652195724244706388137599884002331895496848614840601937273829113887942555351155545998459296, 523696309757899773590856621958408526615141768083454075947053287901426152276541593381411896216225503053851116208834076103014820330894771935341048564729372001457318484, 620826970451287561804163905960039600125890276656536420196273304011858256205641167148233606959989246666327879717038532806603247707070751607381274920512486381436142875⟩⟩,
  ⟨bitsFrom 44 13465406463370, ⟨430904979009897794028332846386811841206927596303841723002300316878912476553247523324888984847290778982228558244810603128910978447382074985161469893828275301624003787, 189957846426920747821709945321139060794176411852310598230762983717707008809943737455316886762530136491066128041259439890919121769685637204854931061269084279898454239, 684804459407562502586818283425375040829814463688904279424815707162782926184768847860121269880221794699742397193773721827970443752225720909533957312402201785104604389⟩⟩,
  ⟨bitsFrom 44 17327520790422, ⟨811346654524778219945653354167068173479984280431617489414318565079442217725274371483871222829702015665921329865873577877749023776766179932023635483742193887086577150, 647768332597386803577095593998137050301815188993119731909582169827208744538438577949171276928774742618754813445229619236228519270871573501014730086358270168548419687, 731460786894486259575673880375314699381683397435832110156441297979210030402171036240449773248429927164553669010173188891232621531112522969160272240382097805842621510⟩⟩,
  ⟨bitsFrom 44 12086694148291, ⟨13038940550075212803904538376070359152867261752075470935863354337417707625644346358927960971705513610456610706447425564776074631793176604754712147377342483626281612, 215587361144567627513875917248036536431358830536116901397618737292744734302138146457291332471730448017164230067526253240267461385758072947618991741677528801858487652, 545992287882075245905043957830596676375961025431288590419123055044691750913460837173019184384116443447683129684235796032585583437190030509652036526397901272807262144⟩⟩,
  ⟨bitsFrom 44 52118604260, ⟨106166334045153036887504031117231188869401692059390436364280815109700980556387270705204438809300384955146073252580481617186435229436312672777052105779667851640930681, 698426712303806325734267172175937936799931875594296789485896811060980099768119793590947346770314525011348869687667386270075198578305606928835582636276694843844969428, 143088609004368270549642728031464140460647537642546991208283869194690074828175927913079566978591463775651761142906695166868321643952819139213498503106737410106528118⟩⟩,
  ⟨bitsFrom 35 22782270292, ⟨457634280795949841850253508401770504864610003912525500697116382884179623662640294340397919244358904458988336214630432290179335153413963630089434055104065356660988897, 327121483099121758006332279807181106570974545180339384973703448241337869661988356560799609460163403820581339824979118757197742411506104981613540368168040706110384016, 181660280329481342122646330146404606599205608492610285210881718912576404911074653287884192192948430638400480726406388281514993964925373799734961391526070906631802360⟩⟩]
set_option maxRecDepth 16384 in
theorem arith18 : arithmeticRow 840325181015105665594865566919791254962947552085909914844230843652141444101295372756474917446159420367097134752993003124365206400988124394151572900540189475692922807 2321138295131687078232635802926417872578849297663492312632294513101337676417542938458452066534688253578240308271440752074244547849198789916936682771307158357 0 153165590449584382911355692703293773457160502804475422601201736930276975188739690477409512780839642340585903477563234221177909357226853380693802624666059969707713937 508656040258614151001647018970160048390660376127439937724049045115622502896104719593313665616462713612295959760716082097242577772783175928982034661636989173309129110 chunks18 = true := by decide +kernel

def chunks19 : List Chunk := [
  ⟨bitsFrom 44 2566464663030, ⟨1843334668476608561842340927868830419253229217134316646399195301819519125958665130481030884924797638993347663995104380499457808559882651833541706796901631757, 1790133840032536280331073109665877926877928962312483825106358740682814976862705503828258511249743806338934517100996879707310898597747416167718700778752089386, 2023930427659049302819141853222834238948188303164228752977732921391719406813846335527852342042727912173852078764452402015513600281277846397275716356669732937⟩⟩,
  ⟨bitsFrom 44 12202543114883, ⟨1379115653231063277947048983547609098132694869071943152910579700423710312252776227682615816458756304583405283097074875303820162511441691397397618273549809598, 1469857658237975646317982103776156423549114437746785416677093449023527621867023571813152741031896989148115370987795254877367886351873464434725244780904540945, 816791620272067325355664084726742400478413392261022728201367711252507372607750965207790720491251103256859230431310248742331648486249135459874633045513607890⟩⟩,
  ⟨bitsFrom 44 8614090481193, ⟨1174933735811036049774807629509875359735019594136969321122592662099283350384824631658981347161912244231187197147283462519622088660794100665499217191615382848, 442875423340910086446302578007159919463355587485074380233933870184210228273885768863307775777610725874450306858656095340410526612530427972655255060341508215, 964873734645949084401350747943780356356390056201958517693558460811177387636708624587564714963610251755515537176272933688100174918989080973834101669205587938⟩⟩,
  ⟨bitsFrom 44 14630246005596, ⟨1483109576643150127703364831751019736635764014541720357548864082708737975601238864394539408654884718957789801634230000844870133286564879761580755625827245697, 747260411394079917802320379660511310751167233252518878225510006739541898362587045850558312195171671773800278499873149802086776891786982576639794553596746363, 1057247745033174875046859062446186333206899469606189802025438933719700774177401390192969021920448269413498592316251302864906049191898725438665629575735402002⟩⟩,
  ⟨bitsFrom 44 9108331701019, ⟨330942305540293180035489391185009259126631828462704996346566975196611558771089009872818488848539141228808065544882239196665445112523495540238697359652647152, 2200779084576274318103871718429550446111528242814883178194038318585642286052494676270189500624759004633627179986947315621519080355145600646591637765861091739, 2115698343105062153450081327803886167931709224421424377356197845085171878912939939564901439140480531949481562855858417743916676915747481556303333998693973472⟩⟩,
  ⟨bitsFrom 44 12374263476584, ⟨1648513613519922764564532069532390759280003948332245638302236457164745528752853751063659212081115219550036580081214714619680817438516876796628811463977384222, 1483760124852441705990208667684389401162128994587499195337182287053421382234435540695481968854755243940132566009599661040723387688845157597978609622290398244, 1436311109168629893587118647420806866348300509149180302923170304643169637054502123725953476539053760452778946366544904161256776351668319734256646024218184964⟩⟩,
  ⟨bitsFrom 44 11418600181731, ⟨1135329104919262434195551592039749374775475714640383242354234395205353465375638331753830828074938365203074789143483240966467644771481046992958105310734846830, 522353641739854748864935493095728810446524053069335725517990935079624744828964044382600067618373104255088077358551070679589924934447019017024684294289898961, 63271192271770779050768807394443871725077928963069065629229572207777918198632967154437341134123081158206695107897412572428751941637481401864001097072373739⟩⟩,
  ⟨bitsFrom 44 784064425835, ⟨1529581572320214256011643715007905089991057760437034932375391104662430465186936821486736282338246502528849711778297482911800616663946698627505226946124757004, 1149020932910272084968719236551260205072953676568453343346922492372823160949831533531229059017794186404353009003273479759020610249630858130147517884535146433, 818177958856413712789031142246097457211558447316516559347625709857663618039803395352510950767572811708647261287768008143634635165549517552548644472293521185⟩⟩,
  ⟨bitsFrom 44 8483427426051, ⟨1468250816308634665451207326502688367725683272746059561820573570836252451929518046079628287076557080213063391345936021002433188226007954336640543709294268382, 1739702366130236105133125555338049121858832137342938137207767484538278866828539537685102775198691424048494022586077432086408287795666624846128779142400287665, 567229808406278149511694674252360839063539249936652456159901069783791251155274199226548435415688727176710323735796257339994459785400855646706810154285901416⟩⟩,
  ⟨bitsFrom 44 5180106064745, ⟨849802050953104921851462417830012618420852241581373926508762884825827157616339400851062113380458017695310901410177245707649080061116288827759419707650782559, 624039179391718070906705118211652240538174273495473623395224130472056164493978832470704303784174728758726107053527364808326747258836187418047879232334671353, 780392870656098765663357783126068701507131160305710267149394864609239197504041530953831877334988473994669211912902726314620966553161898800081387575784732202⟩⟩,
  ⟨bitsFrom 44 748718828362, ⟨894109900444466446414692213021022046710020321059983515294930147963214860391443397369421272375385872774279813217095719119238036697670065674794304480120749238, 1425891774242741041515724196713251134140697358077295247747701928941218058380240836885808595368015999014705958479188773438216931586863581011679985570830126072, 2219769548220153440437545487611788662412131101639679864844094209262265156948526898366417539351295872467035456158719353218679901180937319252765060406464910482⟩⟩,
  ⟨bitsFrom 21 2090472, ⟨1871339485123142455503851524691587458636723943549454612887228721105496394177633904328280510272665104859052903864375640651290655629883503115700261307809985930, 1333788529173486248297630873765027127388520285418686721659384476102845212583895705864291472561833495785655802022611177345976436598711716188725071767144099016, 2008781040884323152398039649318751943195554274857798383938877927610409020418478656787210865784059850232810973413971382562896270370997921323032725292287705855⟩⟩]
set_option maxRecDepth 16384 in
theorem arith19 : arithmeticRow 2321138295131687078232635802926417872578849297663492312632294513101337676417542938458452066534688253578240308271440752074244547849198789916936682771307158357 120029904598804792544866884006950970761136068759100853895557685029544817272600223015535824832320913142934629070752062900151340156594768597122614592267753 950280000022080146992768487804160060534922111604045441923491917387870606605595436843601101823212914610393456664895110085079125689390638805022914775840365407 909972735668955566768420089523493506420417435946333508212526294195597795662597018584096080982091813853336156845826709577145697796149937945968815271328691004 1636880209398805441372171116709144432057804348020218629523584718157632782168295976464445262959802617780073860699249946284616619844624569210099327752149158023 chunks19 = true := by decide +kernel

def chunks20 : List Chunk := [
  ⟨bitsFrom 44 6714723568468, ⟨4942251582594723874752259344803322500647764416049140403222569786906927818852286606490593151212937351935486342786699550913990236516026441209173755080903, 110533488490824974813289108955246838226093317538460760793411639150314303745327383722061785063589703906976247393215052001195585979743688070938221239645036, 112992709259798648211829908115453454492571086807361754211634320247972979108329858984705420269685296548516271533333927710432212187410440903374923268399886⟩⟩,
  ⟨bitsFrom 44 5652062048019, ⟨98150029935621488703724150175832534625711248614599086280414686373277572198381436001488090912140248244471232316333523211094019688217240262559879251600075, 54486180210379722020534846116360910682326630926605717784503356501496846885465606765956450404508828383942846265558388150611195363611484036512902728132057, 45584115082301031209498416477324779266247697637763438801012691477976604786155130091675844060660712955367014862243553766169548646824966659031559411291784⟩⟩,
  ⟨bitsFrom 44 11881109546869, ⟨108363966280804164596191124541931539659229273471538806585268993237087063440596800479246346440644790835055998962831620621764560859241936323967117307874514, 27120907962374261678877739535507029045552609335657441231291257351879526718628284512707854480015748139167278346513160453124789526009212200457941968093081, 72735860361373119063058856390284807880358327298020374659625869233521601768574183977300312821024383772866183652172703067538306823486300917911868882297238⟩⟩,
  ⟨bitsFrom 44 15378896883332, ⟨91860858860073284418187532705838195710267348965839129125781009993726839754019331179881287664642422315239532538905285353863440678236559859281692686797533, 86842477059676615523063073175950353182973806191857331360414857289936582253383715433488738573757493464689339293013105309741917215448470827166865380690895, 1099381478706830888475830517512817598571444104024401608234241027078000115111142773163143566816997080936663150097255256038484789375094594626862310127882⟩⟩,
  ⟨bitsFrom 44 9068390354977, ⟨106156364868756236066668692224912732253682881175114330344756730945921890086823522488190636886729560128759747806882264847135963026974438918323902080481490, 51879651798244184951916962361953203185488149957472251900481885894305212230979668160555165674100439027316261512587707671843799082110854913757414148434711, 110651520958855035650404420356200602228631663343638912246666446402328677839380952707866248074834066297438598524238502220691404095724490615847105274142302⟩⟩,
  ⟨bitsFrom 44 11704238045996, ⟨73211130403095603505038150053768708299954509710827979067970103826073307478002888080148215485671605985288845097699410891040490625032760875403377918402371, 37187216365993194187792465641374428373727026994186535966489217029300462954207597621283078785553042679401670901940395287916243333613011920408126164820304, 108163644608641141455379463428859544098507676292657100879523833274633777539537943722210549000321749251666353494607135506027619428887564464010779411509985⟩⟩,
  ⟨bitsFrom 44 6316197469623, ⟨33238600217541109031748738781632268909738198682170081547094117506996494248857353430631929057176953723237204980049491312745335412467278378435129037805771, 90746478321558949458087012390875020260580408765054974001039580920432710482105920214724780641677574824543662724081384216116700414436889117457954346316400, 54869671229126181497495185518130154575518385238316285192938507735825124353369275525850717489791190257815029101149287281678472746484700314442028156499895⟩⟩,
  ⟨bitsFrom 44 262811361701, ⟨40658325386360489725308657915945429238918299198774055963627140581639701995874585109207508368285242339222880261894510636828510662676310264536359903526389, 117998174875785283142265310356760663494650239022035261903411605136860946381966512658992056369034894791286460642330147458490130414009442538144574108050188, 107309702115499332488888714990704638179273787358282575341733757372627929365735789939403723569166659021137023605632612212200915694756741143077237006946904⟩⟩,
  ⟨bitsFrom 44 17522122721074, ⟨49254711739510063735382798936423382055996120535617557315738993622703698335911868408486731415839505120012537238131548929932942033305640661522849117567013, 44459437666801178094884338813813210461939143057498833252371512166100059627030109766204620820730284447616960202391152032310409162542329385004560607234931, 8313623389604688766478048116502919002651676797280120158443937367951282363212388247614705830551603322547150063202211608549534338604266781872289031013649⟩⟩,
  ⟨bitsFrom 44 9857627260313, ⟨75931459686805623019323026129831070491998658637986694696960385761604744104640851038754245285174574278929814055451864778199715621284239537540467382210726, 70246148204012245282148363736797403665872724493618724532346890367835224892151642591725794094144510236284580359147641459496361451031901077036390265631370, 3338413812726194013712628194420962991111260471097338951225533341940699130381809863096620453291014080712838398752912112248990898581543970837010235979745⟩⟩,
  ⟨bitsFrom 9 176, ⟨60754417248164193284677569508582011241150854782456810877291585828109829128741754121857485140067424777698585425949928694514559981790644910098193482128719, 16953128122917397739662060924149870248862478745805239717755357989388543731204909977556975036836102292902111751601949310058276629149562528813866088400114, 70268261642400390048075445160823233171734217105465095638291108629214911235976537770867357658393953899654521654190096268857346032469208055815127526962910⟩⟩]
set_option maxRecDepth 16384 in
theorem arith20 : arithmeticRow 120029904598804792544866884006950970761136068759100853895557685029544817272600223015535824832320913142934629070752062900151340156594768597122614592267753 2008528460305281442984853394192714353313934736840285849214821013987064787290348691778831054097419224394457268876271189790909781267657393 47722216588589175029722705814051841403243820617434582157874109490029971440002667029419735046586166746815743119115614315593641899543580006315989486513075 9933382120277116364541171798640548001559785949897582602027211586270127475019284316121307929386023746439308140949025636427122879991863413871202589975472 97091959284347537055700448737398251460503586028813869599467832063409467694726558904635789084350787151610166381851647761528148547888314277712377718363009 chunks20 = true := by decide +kernel

def chunks21 : List Chunk := [
  ⟨bitsFrom 44 15244588947132, ⟨1416861980203238714437885517721470634814853867929606580376428260851003361196618283735718629431475344712654819988394464196480338632088593, 191643926984014813388603861129948188909555015252540883576610030852901006958658986160716767992971706130005589360409642273236802962730281, 554404144712505137946782956825944600305496218855621728161377448766055588457007399390439639605519476607242946013777787079207926179490445⟩⟩,
  ⟨bitsFrom 44 3736443643417, ⟨1367603602672336837544667302505289917603735025908756920611255897600439310902176540301140206389899953231970750790877169533401424688570772, 68272001066142870941892211162901969572913708594179843769319671883622054150141870621068718624767973128431425402502609695683864176498511, 222545639270328625300101567304249370028760842845951332330479828471230145859731050350491271683550565754488382310563543599678444272142982⟩⟩,
  ⟨bitsFrom 44 4028369135867, ⟨783088127405720957687330478446405694681868095205731965285742501849578009061180885192709848861478595254777525123785943574290510054637578, 1187242727872126612767383476601237374497435296779683703778337823193801704735029535892608602506933139636860963789076986680131778131642378, 1849721197065857013199242124944168293609481330751521033413949087732007959557923879867435532407078673832935907859133546455902798386198473⟩⟩,
  ⟨bitsFrom 44 1791005572823, ⟨56217689408892836262701935814275243917565438962849298618225163466395019210361251658413044948666779143024909062160477090005952492582630, 870826436946171504769292781694071452169890619008321948951374190116722025607128372327047687419616592883654803272084040867074723409177818, 1949014733506282376302209307408537637792301590706540694527668174775228086372408821484804514425673853958128131020531258509339407158413612⟩⟩,
  ⟨bitsFrom 44 8676563420392, ⟨1328542346878647612326200635399274464009971152509528878660806949388765226672822262427764660761058197968142378064227201012139793534064047, 1912232649899267937297135865745508421412564038998308803965215521927819913372785196361328494853629955000022706799112435139391845826491283, 1168614429760544289276571991130792871738491300369751867733907508378501722885640700028355525629185673117667906823430423192249233002701252⟩⟩,
  ⟨bitsFrom 44 613480962680, ⟨1857109247732998540254267664944999208646907191343751988579579981519169298486048656691396310654748388034385385844313777019753895847219303, 572290126321291874033176134075634037453475009158912364347238048821620880313063782850269406048792517818047650977807397174353100016405231, 214555672014439013204381810839986079888000799497717993265850120471486466508118104468727396939769103188361903416862977011052861023856705⟩⟩,
  ⟨bitsFrom 44 6228492891637, ⟨1254901358396079735934232619466034000739023294171696693060881254224629035389171929995070417052814804676667897596755781411801014533708122, 891847711224591789293687002568930411121735202773509394485901650383248982719225055932593046944874887859485644569350099887382169449797772, 779283960186074869867091050819827860231779040670833836374666914488743812289931688728351712529970174099895866470987191945593366586759953⟩⟩,
  ⟨bitsFrom 44 13133787756618, ⟨1286635931510296053844827084332409711473993175833873882177303395527900120440346559025974343781737289177252097022182578097453866089311494, 411993890277954079699316025900367086614024278594233799010527803788226895493590333383456274875008950125778289985234390748695642900795864, 223667039931974898986431627737909114549849133596448263620754237845910640915035651482993009676533043010301525520433196999209356328150980⟩⟩,
  ⟨bitsFrom 44 5898772596149, ⟨504777533192891183040076565260681229385599380518153898897575885188810228597028373148051331214773090987147923749700197618486506423376816, 921897991433490832253195540434141245836144784953183562692003039959514164849493288311963717952808223437855258018163347877317763274211928, 3954573601443898315462709697972885318352837462523075110858644803206386452730955922989174824685092347406177121171934999556172529882656⟩⟩,
  ⟨bitsFrom 43 1691455957008, ⟨155191637039632542928699376716524353228835125487414755508862666004495258880678092969654948046207346873987312119960090362296017733797187, 1588924867070194087923983178650914068297363493743780013724611376213873212867298410030564467589827412604034075728221182139973265131121695, 597363658515263066232346471270543967692981507216105539131585438624501082062386281436149193389601830152341146477325776436631514023708123⟩⟩]
set_option maxRecDepth 16384 in
theorem arith21 : arithmeticRow 2008528460305281442984853394192714353313934736840285849214821013987064787290348691778831054097419224394457268876271189790909781267657393 2649773694334144383885030863051074344741338702955522228515595005260087917992739231732626076707575408892886389510849842501964158576657 1902529151502393581814572875419548305398542364997328674260928139872811134696533435978768586587357212177512994968898181831248356508755223 103554775185591704789075451613077245954021342926349598957067942781092020333208159272656544364858943340172716237640629499558644232842921 508664365924027261825781601299826347583422389441052401115084376970966955212177337591107013407076639531032654701397091359381712529675603 chunks21 = true := by decide +kernel

def chunks22 : List Chunk := [
  ⟨bitsFrom 44 4298997283282, ⟨2483723705875348509467033775615530120818930160108886977421829250353125561054866221901998727831049429160432867015080338665995968865933, 207081558949047568864218026912174632462185219052267428855222146778351457867324314513868849718383065938743532243535634893029195805035, 1238286000263854550852849391419175934991462583747645910566606458424989451257045209573705572710493800838666326962372511091840404731274⟩⟩,
  ⟨bitsFrom 44 14219086458555, ⟨2234071887480421728821176868743429091661342508549668823342530683468555703052565395753391558185135699646002262573852272994034943282015, 1412683838102174172628905383259015767009346218054923768361493058199946367911474492028492609478180564166286406383738759755438020879882, 522172861762891468948518926433513687180520695265490875513452507379946109441465084223019603100343531050410112035057297451608759378716⟩⟩,
  ⟨bitsFrom 44 8549641438716, ⟨1864651833434039408792623296403346499254944875861957693149180367568800434886658612396884052507455136618278464704905082816094503029076, 1691783381990846676931928286736257130507080826378837063429404343368229616893080992775617098481064809700466653724944414044120392017288, 994637275391845059540026024786614807333169105911684614589919736965610585582708720285184797737283485853039014724182847183670145820306⟩⟩,
  ⟨bitsFrom 44 12922127744826, ⟨109858008858696046218905640621636079652353812332563662195965608030458723587007913665427492016660860749754853034881817124459236162934, 1757064734621841261627601362733662332282153421377637860133253340175899160180274698336470110978455278861465015118767999150757083012009, 2222532439658413496606478178816071580153713998531827455338161570694097176246420424829569188040591688007420687546003507879305842741494⟩⟩,
  ⟨bitsFrom 44 5784375613597, ⟨1381763852001712215006553188176829599421406373334758433462987135934157847426920387461944227859545749380403640402772253032164248621318, 1461471797758144140466694810989564068597539489013139006659924136773353237080478012155546355345526452766651134683261775366299174091266, 1684964825990810752364301181438805792643754742849943240202978296851767251798979374747522634408141200745070386685249996682556076123249⟩⟩,
  ⟨bitsFrom 44 3119185592083, ⟨1078783428495784197276626303888261872681978661141020582649535238295064905910656337941079784377846158017302458653177108431861546813594, 1414387647487900429512824258819792020885565249876443653875845443461862758537027481104633689658153471983053705203373881812397653696775, 1886329938315514546793613134738598026241263175129881007817793319287873491824466450329740051052890395015582023607190409503346665652382⟩⟩,
  ⟨bitsFrom 44 5995205346704, ⟨2468654392981192795650343610846752218963991461699425729078147445907081020211882741523710317798891058986495995309047483329721327259981, 2508097572250256345695655066643524621901322264901952762728503473821972880988307283532855921381010291689607093129790011182231868884066, 2497565138856243544023532414117085982642480760885599384384112387369665744679623647918141937917047405043842658541477268873403327976599⟩⟩,
  ⟨bitsFrom 44 16960140841616, ⟨1254092227316538548996598496067790412507714808726432969072157170136458987421826414905358346197277416300031201211610273199287985665655, 608734646153162451538314219736578460147026486484761473226074675823772719617415342741248134251491000329028207856406764434516519541311, 11663112415202248229354354741630128670046498407830455048070997029837617403131644664386749463650078214905743664498569435522080104287⟩⟩,
  ⟨bitsFrom 44 2039162649630, ⟨1169697161426828132824148763924132812679811717791137843201023533786381877699907056929292657982943839674402631451615997924033796588281, 1351044019704007066063353183535062869910244840562692743842058173281235869159740110878087061299297497014144403160584713807919390616955, 2599476808151525589872785893108033592060410707935702446723350078604588345417011997729366250873026669255065804275316981176029619607697⟩⟩,
  ⟨bitsFrom 42 1204917204502, ⟨849635935667243129987259636089486504805725292609834258684743504346055613452799274069339306056466800392110075597710315326974131971218, 878216809935353091882947560749848149312879688570169439074484551675048077929094765707122238063380865652227859882572823809582946383277, 1876872218080292251918731547736127458695879216498289564753645440301457852100747864028214111336472955333085248286063570968828070872013⟩⟩]
set_option maxRecDepth 16384 in
theorem arith22 : arithmeticRow 2649773694334144383885030863051074344741338702955522228515595005260087917992739231732626076707575408892886389510849842501964158576657 883257898111381461295010287683691448247112900985174076171865001754410450409161147604638689013840253869479166550965469588963048650263 0 1535938290421398845245469242069718405515053647961975313838479223585073402662022710859325421175661637487858648960896241419416940280809 275932515898669738615703450529135446793754214444787920806991095658996410357314919292584380042501640989088390536059428694651414343651 chunks22 = true := by decide +kernel

def chunks23 : List Chunk := [
  ⟨bitsFrom 44 7328960956766, ⟨228656881435237418718876105395901696995621948959443142727487330688359137945664008355208667504731146404878303743432638583992092528573, 693046002428054784377375925891579829412428218215282131704109117516886023546913770091090883499610311011792343465969080016199488816265, 459878509502989793684127335045044370119981047848999443987126036945060638111413929914222942757469518201142733663849510845518241393982⟩⟩,
  ⟨bitsFrom 44 7249266827418, ⟨355407436191983311051352444972797586688870658175594091084307682067546687699084910098723756663785747813634550548751383203455279659143, 420124831979393553733803707390186540012071683757898903266469316304630557133613269402325930646649657695454964184875662731193423539192, 74541293454663530758437948139081966110963645429559882597884539554754577605782740532665868582481412683929553905594547050438443549845⟩⟩,
  ⟨bitsFrom 44 4198159180295, ⟨525444064577926985294945521314528376517035968769579068690699474093432347481061450125831614405597229566489216754222990951461706005860, 610959995708145740645994052026338186074178167019652915213525071882477041725871741622057930911236206846898564874057124591870267201152, 670540345650297959074420881696332484576820585338552687945437576727228086751124571275015559395716864858571409728174209732422691524258⟩⟩,
  ⟨bitsFrom 44 16734908356085, ⟨611628862770858230439168436588362341400558850434741823444950321342484855322195349327771618941440631797242196371407650322946356133984, 751384105590656407396020956687871613018222874106564742337599747324465123003519461932856530605601453408210844865741262323568083531365, 413959539870316579337367600278477340273180535045417703802226393897609369671030078868440863614019414923920360838854650630336682995446⟩⟩,
  ⟨bitsFrom 44 14848137000658, ⟨836359164899584111428120156195721957958808106311631248291041301607831022366981947190762210887410826323129411037822361643487768975882, 874705417867361562503340824453820888656944682021280384828308313760741341581635288367906660539343644727508057674593122401184529976279, 69720862942297603395391898860369763045322723611961929851521235547260906730405653117137219937950254352313303261030706821352717441618⟩⟩,
  ⟨bitsFrom 44 14852513452876, ⟨401243366283391717483137070021344023468068556143208061951661355793041580845273948778241056047677085426212256317979167195851253398994, 692756232500247704991654598263855777600181849758398062976325377963885412318063171827735916782313178025126422434051376794029714987319, 826676059180693377474594257788932510685765869062067573566325968686972494385616558637572977455844783150366172015701180265777563094307⟩⟩,
  ⟨bitsFrom 44 8050223021492, ⟨354847645808988362411708857684708626852557066796588881201848158318368959116793059598764939570640180243555398664751956220913011341133, 679170718953567842183411432875379737692388943524494882427300101613964294528592054127976290303353592477309957957648464148191553408636, 223034681685694621231566273712591694083996710957917835379085800042536085120328583189149162775868879353833173919280497542391793522232⟩⟩,
  ⟨bitsFrom 44 8648349402060, ⟨202429740365259308958978460696894526044635484158728271058278345837553823019366000477612816702021164448942793701540277492086291761448, 261488304240509727787404846518517005102220687828441860698278051128989609249188006992576588250833764712342366648584293438855999170155, 480440203634216175716139714623605006055550528920656558711318418025532635253341776371256919884753505444839781381229641233698711472871⟩⟩,
  ⟨bitsFrom 44 3858528050550, ⟨832265684020270493254398888157740978224846190714994484559100754132106203202914051297927355200627855843355465057134107695401288614880, 33383514743337778054123746481429447762695971853317701230885831788505823502574873288389769949686467478651138030983633028846401556798, 797743799856179314867431420959840975533782543972562654594648732914025331027656622256997206524729311435130990139703907836226237253825⟩⟩,
  ⟨bitsFrom 31 971011730, ⟨518968980235146932896822765377079729712163763802497811525450551029270919858384925412869653765344839595634360575110060159074141282262, 569708065953611968068267412193158144106394301538018187961401262524069507152948179945114081570971909012629429585800859764573604723755, 235218421687544099386904679961501773748021736756958245810360968163471347133378953900906859078793524715757393859593515108174690303122⟩⟩]
set_option maxRecDepth 16384 in
theorem arith23 : arithmeticRow 883257898111381461295010287683691448247112900985174076171865001754410450409161147604638689013840253869479166550965469588963048650263 490971594280923547134524895877538325873881545850569247455177877574092844524749087138041124735245767051088521337158290506371856019 676001188476907260810913344022930886478368344139813271573999832649086914930892305820300653520509573411825644434296505351293243995813 386390108375255082648007782722854472437683479162457699389952649062438575900856415073004819618161433191991311414339499552862986976384 831065946554364791509830977681662888299035265777982011771801980774228910552470201995479180981240016623123932492167705981507327505806 chunks23 = true := by decide +kernel

def chunks24 : List Chunk := [
  ⟨bitsFrom 44 9123754787610, ⟨397804066091397794885003750203486780911428384241674843746880987227130740552478190829803754945823491023928158488683154613073578885, 366850543061191886614674011113249609460721579025583067594234752471642601009308498145633165885221547193192100168274606227566569142, 288481714039034371111311045105299307042412484574262720615114374620177921283635483957966019617334108876439482992422408746416793243⟩⟩,
  ⟨bitsFrom 44 10674209657178, ⟨411520362884269100048565437156937229958104469887445444341153725207135097684096428636888168174468330611317022155398454842099996634, 382853217332423438849675345916980788965114701453738725353141888867499723565601128907085084756210828452625025969840730604615861002, 294880913922881650449374706242876487833554218279599071353765991927372996036096467790291528096437657897651399502346407136307681590⟩⟩,
  ⟨bitsFrom 44 14710366695746, ⟨127287519626211041397240008245762037181594677955938487362412427989880796201684487169110273655491595576381173515855811224233981777, 330136644066311481839689347336798564935841143982926670150563286622305543223555374384620208597190800131091177714017594767437503977, 158020215318829253890547447822241798824403282947036257902289802849022992187125165881872920953463654524957038389534926526761923070⟩⟩,
  ⟨bitsFrom 44 5404249724406, ⟨134116583863359761003790221986154188561366395463544270925733177000398739138550108135622496347717033816589599508681357672125315354, 129813155250287775883254410383518766251685441425843398135624622721906205061223792630589956097373328698013537760267588324805827923, 295203782033717176734943625861940772659644110651156789722419473424285730965624581687193747293826796449169053479967479072573141936⟩⟩,
  ⟨bitsFrom 44 7704732087275, ⟨100459409945844839393405383612919543103180053390763345229716582681705348030014420673073858374496766658425897007934360585918845893, 86199910121400800421610731185109738648921387630690119908867572412594182436241910155093082954685056039258205751204958481881831890, 146130943303225782815938360344070674070816575073523753127502552905792190819843398195632150960697472038663065243486042274913446561⟩⟩,
  ⟨bitsFrom 44 5622905431436, ⟨62697615848892678339481727403940012652676193411480257506927073965253395066484081486989901835374873312898677850712702792489002339, 354062533715717792500100581046890647645610803981201247142775099185299351521153334068856798505144870087376445579314417672150663998, 134615263851688433569429392022228972035636049374645780796921230832662572856432870595007777020513384294579125816902793228547507264⟩⟩,
  ⟨bitsFrom 44 9767440229820, ⟨371266606392355633227690989305931429064241906516206845541031762094431790278297482420726917095783425269243643252743802860536543265, 177879411472960535967204545440106581485847986794880520606989297464438131478061273848589932557507049021773050694122892057142057856, 71558347884700239038446450723210917811486141341641110257931017855187711975620322368740272654026096323550270932943490514022480512⟩⟩,
  ⟨bitsFrom 44 6328641192572, ⟨390317691405038990339193604612162992144715565117831719489043326688019582932187338306549614028509664751618768700301288903361936623, 332538096277891692483672933450005151011135348846648943071797272502910173203044268044355679472199184098834330978463287505238272069, 14600209108864725823190139010885704908078506417798504509369182116656053883145753708135852554234556217195371121706585830735019798⟩⟩,
  ⟨bitsFrom 44 15955951295147, ⟨269904059657412494520597950289061903472525918105821315457461684167509575779175590018287322725058244649731922043755885908320668761, 376373261685374779897289301593724616563886249634426343544679614817618559038271394397243685485384636385835853501056135459393077549, 375251901490534141584453678059206518235159742607881083607266948995243960473136863360388546348224653016562471581659942194807304969⟩⟩,
  ⟨bitsFrom 13 6116, ⟨274744450630062761572585940650852883766379714640419844250200278989966495859115617828232672548703247183653162732652863601417353504, 357750179318331010856641034498682717655614542544967810135538290062645760322778704232889755690536182877796227784378084052840455560, 349613905465259632227798295093983206606957239956788653097130428809892990724151286628320526343137201648290968098984559446991853306⟩⟩]
set_option maxRecDepth 16384 in
theorem arith24 : arithmeticRow 490971594280923547134524895877538325873881545850569247455177877574092844524749087138041124735245767051088521337158290506371856019 2007792789852181697907950648286891036685770615215816464261174882807562562738826768247334141119549748239699482596678535837669 0 44010123521997934844331051154687657275339566877197736318698876454389329283531174347730514667874722576317602614647502343461821021 465153794986435139242849707487591697808738026168594742434022996238528392251573083158534929314118846241956047832715067496096593860 chunks24 = true := by decide +kernel

def chunks25 : List Chunk := [
  ⟨bitsFrom 44 10962966137043, ⟨1025131146135164083235303176711763712861293746124368214794887864460897680540643157600559171957541225058692154077973954646171, 1392776890826426295740425008745313575399820480704744875116810716563954791482007182741201004956698229625183267781217543544424, 1604025352955685086310447613994312375086520260457003236619988673745426106370260069632284981059480413900412683109471041515245⟩⟩,
  ⟨bitsFrom 44 4295157264958, ⟨137962958907329772570237260469948818339868359143047068974957541453172721092908784964437836475437503256140693101172071001308, 39881795471892896904943672154604083733332662759193834483450915345836507536924274725284049641696470499915230639766074580456, 1911643070357044399462167030657969815844651169489176304324604416388849660654126982369543215581101451198267437455720932702611⟩⟩,
  ⟨bitsFrom 44 8152117219794, ⟨293507585610455361328187343089246075338808000954098644648257841450101005564291568657377273882996215125075637023811605479047, 1288201135665164040620298426933799400159647754295072356531025170088092092031269352510016698423571211350318838444690819816326, 950774848619602553969887783940906761069597640938555154311539297711642536240774596383454525565095395150064460637019302467372⟩⟩,
  ⟨bitsFrom 44 17031684374466, ⟨1959262221546320215140792974250728363759673030331309503618222221863995285547570826366006214630907919551724783832799924330506, 551307916706958091719493664705146516512419900234420554043553569160134610647829617938025989090475402386342084501537892131933, 1181180383990738872626607841977425726225840879296692197542117322777480680611702658974525211589130550059681135522490973344911⟩⟩,
  ⟨bitsFrom 44 14224668288555, ⟨1393029029958527833361898592636913833611276288521688042423868025508049337480426865177787227475425076032206672705589246686477, 1983948031592666649120277835179277917721442837705532679497775455899478878059993286760020162246116856054805112867336572132398, 560135914443583132928011727580646054619325126148994670041201964453152781130224566054659546135706027626075988850273629681156⟩⟩,
  ⟨bitsFrom 44 3117145642314, ⟨1061476084165026171024685372331069712342870963675482278331385803233564178326351573166769215318023892638519285505851602530119, 1486437077553677658512705300948757218391624582295655138339778196908620981084191375690964175795790078223329946709029606277497, 1372443928985671955673695040645064897863896167192024775403727653210755077111837773738112301561473958142957506402926268511817⟩⟩,
  ⟨bitsFrom 44 1607047035540, ⟨1350734689741026187955000742278826495611639981765641707306241722928393286639644220321867485405710621405130976504998245878951, 1302656613944817462072773972395586462708830649959717571682971329178906739089474206813088325138923071603803251916037408928020, 331667338052429217194618272939758837057635343895418402908302986370559795401592654855429658148173261640980965007818745522125⟩⟩,
  ⟨bitsFrom 44 1932399172830, ⟨470690845221019359355978347288620223173127564354178286877084276840067875916117769252305902851128864331317967974194830378533, 578798428071019449656916130304243401057788648375175655133481119190828940586889650972015733616806167436697882991131381719724, 1607018566499421627497291363493966816894788081312602169519332356744005270216111065513148959621205846000670818072794563385401⟩⟩,
  ⟨bitsFrom 20 987574, ⟨1650620345337937464756190645410605906511100398916032575825093796850611442023394570758952276892526102973260586274715321146141, 1008684111718315865805767515595293909653320660476639075394710359263344812496402319057549896737536156527721144602142264449281, 480381640404479125856047317305224474344569583918793940672399012523958621826771681896466456383453598735983083243128983810378⟩⟩]
set_option maxRecDepth 16384 in
theorem arith25 : arithmeticRow 2007792789852181697907950648286891036685770615215816464261174882807562562738826768247334141119549748239699482596678535837669 15614319326296483951761960259503891307827686047377465646555076090814327141151769233668420000281400795401485750711 0 1436482959414140398519160432325566698807387950321099144878448222803229052494076384953191861567383620334187173122531681596069 476861180015802616110039741982268041302563605624631748377983691477653399435964242514059833779110047257786698466631577117712 chunks25 = true := by decide +kernel

def chunks26 : List Chunk := [
  ⟨bitsFrom 44 2713699951288, ⟨463496863943093170928781433729840138668160539428368604949761000089967317533377547133416730214275184959109390258, 6964990271314467393671271123209008484763259596315605054130800607144513476636463783356029556466001640606784850285, 611424434829120993872814052230602994859844712598995083133933043049031269490645304403009659289156388371687643957⟩⟩,
  ⟨bitsFrom 44 6181833796311, ⟨3168780509620965138965408430787398237794252902014291827155510106084705807351521834799687127405927487171488419802, 10975526718720329917002936814618511126254862385111433185390469764464849144359423853059897284032091985982403183264, 1725667183413700898566517531533498923332533441813124619657387523145163097812645514971016719093058866980448558332⟩⟩,
  ⟨bitsFrom 44 1496748989885, ⟨1106011631158432392991164456976772121833955860037422215174991973469029895377099570793643750979430552947740339226, 7220204300440767929383961935854368965451227221559509037365341786508067407144662324500734166531821899246398748511, 418888867464998908723965105422765767605377909397788319010267317784320320662587707831466096369921156334158027685⟩⟩,
  ⟨bitsFrom 44 14847982273196, ⟨10294506551582748480047334599065369993480279799431655119605829383053439936370491697293706513070189087251968704929, 10481574176296314039689311002990243840541516942071847972992363394378888924090918607318443070188323289004418490403, 3788942758059192142407548427757615437785115191342516710706192365556366415313756621919753841990885245772513219829⟩⟩,
  ⟨bitsFrom 44 11699626766015, ⟨8085962047487382166034682854616396520601906256237793967172197909077679675113112197920380804600253399674237544156, 10854908959019605902986167739777243281275793015641098928842842491381895166292747827584194545911157285241116183942, 3348257958038488852514204104554062444601438332523887917581904594202025809617163441937402431605055707376219972571⟩⟩,
  ⟨bitsFrom 44 13091457111936, ⟨6377428547445915669805436134890913397255498268877265186209079226443602675530738257553969025602329285658723319852, 2189710048062400271946175472485981821845871908731736084026108099058958301543756392036085534242149643741555846462, 13636035945757024782950255100298939454153484156905704597144487353762708445376360275963290174400580527611871909112⟩⟩,
  ⟨bitsFrom 44 3571885988477, ⟨6709296874943866069744793917214363154714471181378442133346599831067177298280866374116857117983225487974385726667, 19658420153473440867223916658418879765673077220839911296814966820236643720084805417302851010566990195815316847, 14546634966989342809345621681513471525820165239052937965679065411911142273076614626100671029369032038211548149397⟩⟩,
  ⟨bitsFrom 44 13420152186677, ⟨2983806903522017814574649097202575593738130383992542306809718992829801571583538312615680509861308218391836143708, 674874487317205538097817775861371574526653195419611561054357124277118644045371526528616732137079919465019582737, 12268713369884878946503990738542649997375314001018461790236316094176905428456813070072158755234239646591258883197⟩⟩,
  ⟨bitsFrom 13 6180, ⟨9987693815115977884577365500241309086549754948265051393650062864355476773789296379287275517306259108558800126140, 10066971572316108148830129563678475861043628961254106233357605534050288964347181354544168461563323685085372963352, 12076454651559984281808822936687925720041332956544992560596779135826450458758928245787928499013876791008733378793⟩⟩]
set_option maxRecDepth 16384 in
theorem arith26 : arithmeticRow 15614319326296483951761960259503891307827686047377465646555076090814327141151769233668420000281400795401485750711 86746218479424910843122001441688285043487144707652586926222861090590373727169036366792539544098264267752912933 5696099397483422992119405582384735785055770984117640443369047962120946599069806066497918348519210475537814879037 8219608325252038886171346397427549342205616812509112296333780500764626905117775000504729414366181821829527637598 8063499989565083144513254276643702204615376977920007489411604236805404414734684248917039937325170970765054776642 chunks26 = true := by decide +kernel

def chunks27 : List Chunk := [
  ⟨bitsFrom 44 13982079330847, ⟨85904422698248530807523402242247756142389790993842054761846622701381960032234349513655528965855787575199333899, 54566057936145943737649099750635818234543867366097767954119901038832380070669692531558114848639040271847250886, 65723299053043895531754679265206889293356768447638594602995868617340893244741838009089501949664034775901144664⟩⟩,
  ⟨bitsFrom 44 10764402856451, ⟨65993303873337868973560036738524170766910103484352951758526996964472627002429665195289639678904713029576000732, 10866097495589620666127642226208162959860237891783746058915531868725303067819181788496378475079543864048983676, 61075088703294442027272902949578624258648512852294628266726080897245686944535617365116113499658792713048977608⟩⟩,
  ⟨bitsFrom 44 10493929986820, ⟨73004519564110669599374221707309156517481250757243088448654403972722848654646934824956380069091821853747158150, 75361703030408487842369585208937620423194856197637317472590456184688184318009137788378058538862778886706617911, 60923934060291719622666706248193087928962336525017199060335463224006346860349245714333104578938376891118261104⟩⟩,
  ⟨bitsFrom 44 2073130695363, ⟨31186397272996693744316982287672392632444841961358030489446036719511448075596721825358551830061676725830848967, 9962941530361418327001102912443039761340807289103537510136594594825346855243450371325162749061062597970870443, 33016617782185705354282431067604727060012407634551701388889356582871163834807595847401178119145172520417362341⟩⟩,
  ⟨bitsFrom 44 13583667799825, ⟨77972483546331379136449336400419275817253237781376416946430314413416837573825069906872584232115092441087027083, 15401833297603510548864286955289435583676949045702860784730557278183470002520312447234904806615481905805264527, 67795319898619639347602812127428518373777486145269278064435366288981710777006254828697123266137366499656278339⟩⟩,
  ⟨bitsFrom 44 1912104154550, ⟨28329012241079729056436948000410916539573674070110429862930627071123192158220822718618359224805254737007489746, 45073192041609453336112529553764468794140628143009124793130918348477657750398402257433795796200603973309958298, 54550188568768111835486749795710224159803633899293913728374215293704816098558795336666075557028446506190583547⟩⟩,
  ⟨bitsFrom 44 15930777841994, ⟨43444970444845484345222608516998498854221881496805741350375295188039011181059783378110347897432091028383223830, 56034281057471591345217886231164588791223069764085896275265042869561667917988604468418725131402652954204351396, 22637605539621169155623193204457844404791180673621545403745934166010092421197773580960715063310187506308327380⟩⟩,
  ⟨bitsFrom 29 350200790, ⟨1025070787517080605919919096938392108108369394226364775359381717633226859021435051898398497129392187550849618, 21865861722117250898361974275339187495151751689541181849134836384054354225298644800312882832815049501777451216, 30620843442936371839744351375699327419786091736943552547766087125092471543489730283700500477404521318564894176⟩⟩]
set_option maxRecDepth 16384 in
theorem arith27 : arithmeticRow 86746218479424910843122001441688285043487144707652586926222861090590373727169036366792539544098264267752912933 502483706998002112082477798124376140259013836807149820983654365876818322839534542309495265393152861143 46987101281430590979331923366420292812549438226816892325903749719662111003913322908894122138867919006727986886 57527169568805842248032034898318616028676023364256746737170506176427231598721644977417469842943245052470154380 65603532593999346275018728827271662105003639434926189995652748913226647479344367504260927426276305990514551460 chunks27 = true := by decide +kernel

def chunks28 : List Chunk := [
  ⟨bitsFrom 44 325578588593, ⟨107085144131378249599245008554604980393430622266830284689280953629213570299126767446873646244479949086, 43113987175584550006105845829885064913716147204989115291786154546925976138770372991207752771639333242, 139069957886163555813786362868594549375215023868996336997852923408694420160710305269625245632128815210⟩⟩,
  ⟨bitsFrom 44 16504303532020, ⟨114970569110422007985542584736901680101970319320859268396112561692996803208907257679524027070546334263, 321735865832691376831276543360965117335217923608378520833243125935234088640854208211660109273786217835, 68906327994963044065425091631840208378368584045952233101580343689245947147067604817357019896846359219⟩⟩,
  ⟨bitsFrom 44 4215459986454, ⟨321939623181377824582704381221040129579928787907494257389672894299411632836177940671873932289010266171, 427193874624318258757691801026074295013262885648872444432518110947259407727591935951687720508522848287, 418635278874366157101142789228062277670017046247719509468545575001569508551593780300624057556518529865⟩⟩,
  ⟨bitsFrom 44 15674567198380, ⟨397636378848963309745617295304388693940780472044513656786851692152880358837208997501377228718236408715, 362552113731409435375016226990232951104918517067185116884056824137752942977267490288607734409690179941, 58511485498069448248638783908188862829649082464961025598550898120376568566789102022115065018310809590⟩⟩,
  ⟨bitsFrom 44 9432923668991, ⟨59403218720304498193458431019697430906649113888537648728207970725479945568275484331669504891582260126, 344240891261253732140951920031513338859974630374141617766473878326937726842604342639426905905427956751, 490343835273965615144940985275579387909880296972621956234642394418453990587134798917586041221788851229⟩⟩,
  ⟨bitsFrom 44 5854364103088, ⟨229716619515516878098408349430891087026654139528141226617149813440932125746778969958764114015022858185, 105157819122441588627760106636171011480004872040023874745284910840653826596467767111357506965566795346, 44480868750727831272484650017033321269163662446101274509733412945023080908694752258503221865285940589⟩⟩,
  ⟨bitsFrom 30 618041768, ⟨309111550605900755665952073577826953677984504900829978002020659716021326565624397266012501063656074276, 161183110592935381821153301958010379301598253560829376123095593015610395738687580480630507939073184974, 57021945214597484826381819742224042731127429384738671359998219414251155197221604549569332554591089216⟩⟩]
set_option maxRecDepth 16384 in
theorem arith28 : arithmeticRow 502483706998002112082477798124376140259013836807149820983654365876818322839534542309495265393152861143 32417740645604919228569092228740142152113315768869087445905485499672579193397144167289257 502483706998002112082477798124376140259013836807149820983654365876818322839534542309495263040293020631 150146609513186555299094850008476571011377665207519513380729080983347861777374379974453359172215666707 127919405144129654351235791285751534004864258467706285917853154980630452736936105137562303636227944372 chunks28 = true := by decide +kernel

def chunks29 : List Chunk := [
  ⟨bitsFrom 44 792374059994, ⟨12728606357492943970650009881637542500642867967381120069531926907666967387820214977230680, 20738461378412114675531637694416429412340992425597113984196330123122561357471748065697337, 8612574541632758132984774041124084526347545185278157299735836111951554421897072628022162⟩⟩,
  ⟨bitsFrom 44 17568863240869, ⟨20678794777505649923703762553782840300338360498505971672357928758680009558586048196724836, 12201736509358597761552758273490010751177893995071851406371642627342771703199978154347153, 20844793931524710356667988036741611265971694943554980235596184463366103471974508364357235⟩⟩,
  ⟨bitsFrom 44 7745005129004, ⟨11346743142478665367300900011808202588730180406074634706884273455731209624357307616657667, 26794097474805912091053439159239953961989728952327678841364120657953628686344193638796759, 10115196045665697131874088170610488740104063576726934896703039541326480716243363507752158⟩⟩,
  ⟨bitsFrom 44 9171915543800, ⟨5605798177016081618643546982408442191431624836238606879504294534343167207399400272873320, 4603499683531995061094285227346598226247448507241494947654038028844692647698316596355554, 10837513022673656892157514207952113261216569897772393968909699883808758311012603460612915⟩⟩,
  ⟨bitsFrom 44 8980388537981, ⟨3219547059631348488695477852576484885617920685283754208685388806503078377719068691534606, 6032407219001686265953946463635643339001814266393950120121731035708890600430321918964640, 22704848888868619822761663093201991324543704804474963524273377464392718029312501260021960⟩⟩,
  ⟨bitsFrom 44 11790996586860, ⟨14241668337660560463651930956442353193023023816162826449928739921147071083988556941313079, 12861478287400379630900400249461950575627781024451963719900884646532675272108741873999915, 24552065995789295885954635828484938522841092370246092657765760718574403699087196345980053⟩⟩,
  ⟨bitsFrom 19 360136, ⟨11628914894511822032491222413178895304158964825754543123138719634422102130853973592520897, 3609715343095111400522751490995336201066882974815936578982540430710376667560016544996409, 30862968558576203901083342850358403898860249302791896995939392993886074901806858966731319⟩⟩]
set_option maxRecDepth 16384 in
theorem arith29 : arithmeticRow 32417740645604919228569092228740142152113315768869087445905485499672579193397144167289257 16241353028860179974233012138647365807672001717794986891957558945426572430328088329929 15860846224234841541912937386062017536183442295379869593052156513236828705727226933968301 10817972528291716483654177094452808796688961450809677924617862014630939142982210397123728 4069733987165540809282397723797796569137823581914148098861024177094630756203817795727085 chunks29 = true := by decide +kernel

def chunks30 : List Chunk := [
  ⟨bitsFrom 44 1385424385943, ⟨4199542980863320719638813596800260002393417308745261006571390527819484846917498670433, 11525763652041589008704591794987050051889943112181037055929000038780035113679968961735, 7113990991440106262851625024248030198811932136030659290393378995356019647801419091444⟩⟩,
  ⟨bitsFrom 44 13028191913163, ⟨11357222525506198241788414710307531088660214860345935499279381292092426213091630425816, 5946507445082093333550305442430164438510047325446116588031760856031623580043508904138, 6973318616291591687481648911606245272795398077465114490381494673350934125777783167972⟩⟩,
  ⟨bitsFrom 44 14237232600539, ⟨5838658401724179827625928359757154334148327312367438427215335714034660896427984636876, 1576260327499401554155298234460957957496923221210448148155116126137833229668180687214, 11565240633682402673324292905081108737309932715520419244083374432375585203929000119783⟩⟩,
  ⟨bitsFrom 44 6673306515583, ⟨8868967908208963106489962237996889160325601418883520368368611562097532482826284489370, 8185141981733800350501587616781143250932369864350562449526837184423753708616122410037, 9383890468058520195354519736332389847971284799865008809206723966476702776478782049788⟩⟩,
  ⟨bitsFrom 44 9522617393875, ⟨2044932871947068377875119588060245608207115755546621399642188218417127513492438403238, 7278726825982168885420891364138922305580545237961205785852448732862832017481348802826, 1164220341445654307993445843930425697895963659423034365239573858162709123234413725528⟩⟩,
  ⟨bitsFrom 44 13994299876834, ⟨15058257778394399969823417980031589824423952746751391374782577427931876040374734467731, 15278863423939022294238122682875747567431927496660399063042212690848856551124914124355, 10228801783845207133880521311364158254601196567425800294609263459425913214616111901742⟩⟩,
  ⟨bitsFrom 14 14104, ⟨9448870295974395136466912501977662407704472249222835917437436029415857830614289653013, 5115348587984915937140419338240561858108171759853336944098042486437276056770973186224, 951282049425055258967378913878013086123011327405297520122315457606696908539070815076⟩⟩]
set_option maxRecDepth 16384 in
theorem arith30 : arithmeticRow 16241353028860179974233012138647365807672001717794986891957558945426572430328088329929 523914613834199354007516520601527929279742208790997423539150733238338911139970725657 0 4836066765248389372155463294981102748017754520119394191450924412036506691616163809543 1889221762318753053835918014029064087223883805752214416442067842266457912128296257483 chunks30 = true := by decide +kernel

def chunks31 : List Chunk := [
  ⟨bitsFrom 44 12121992978043, ⟨10608377738007391962891500118622734111852907751146104988338366278741764950486187306, 219348327189031547606249081908977835124783662734341250393632116788887266137719149229, 442352901024036893533867064481578014449589827701436892321422140886524509687236375474⟩⟩,
  ⟨bitsFrom 44 5066242314621, ⟨266251606933713609808799649159227724857176420475711233341300907022332742429490667787, 366918378653614780281756363249166640454894465812004566276355625408014035076177556337, 459286701757320314569619134591143349491784241990897227345694582372356527521572622471⟩⟩,
  ⟨bitsFrom 44 13092352531746, ⟨428454573137722085004606521916787610931371607922414592359962038453100180187401080144, 268183815039962280321636868297697620339544590681669372025240437358546169942571453154, 237846227393442407766484475113324834462054188853889184752686015104577212737968037349⟩⟩,
  ⟨bitsFrom 44 4623911776600, ⟨397466327257930543872744443114572672552903414063148118272121055997008785452104227231, 73926781477819658020196933043270238357717462348465168142153613477923507362323398661, 205698031989507814593820558527631191023694287030218435615935068129028905802689378737⟩⟩,
  ⟨bitsFrom 44 15016415961203, ⟨358004234485939032336063299862135473661128956320013457410420760050120774482268773843, 77626861905638755957661321438111482020785589332818050607070055634703840796700922683, 483463609385199688480805582982785479848494110750347420061519006628515638250476106095⟩⟩,
  ⟨bitsFrom 44 7860246406230, ⟨75533400637398507459385533101353667960539771221423275133962160213391407469195638840, 197196631527005355697493555097703536072761974862178232137561622549034030191840144688, 293495526587872269670525487454785999232756791353988288975195351951694530217581838566⟩⟩,
  ⟨bitsFrom 5 20, ⟨486666280294350051473580161200083077117007264520937121421224203660242309724496520280, 447819074761934674324371166210181745640392428690955794219264886837668021128572225530, 217922244782959004825665371371296067267839253421508710573615288630449500431511363999⟩⟩]
set_option maxRecDepth 16384 in
theorem arith31 : arithmeticRow 523914613834199354007516520601527929279742208790997423539150733238338911139970725657 1602185363407337474029102509484794890763738563064952502547635668912625641179613909 0 270839481832790118534093768005021287591241550008686804596392487209054096072592614085 325036124019269178238316831653050685337622174306956053733411843978470973907853441179 chunks31 = true := by decide +kernel

def chunks32 : List Chunk := [
  ⟨bitsFrom 44 86619348610, ⟨1430839435020526295260625445014993701282001714099883424437123818182904519998766749, 471688481173841838722270259452804410708856925531080813332956500100159531311362311, 640667713796405246959264028807611880888683940291249570984739357684891235869812071⟩⟩,
  ⟨bitsFrom 44 8159163238970, ⟨1439074559432716129109963655428326604882953216890530781054476216372280304439590492, 188897509848807717596088031097223918518307750177918710146790123007394270906820714, 985356381465903526511879271601301737248752861254194479402572078037167022615073247⟩⟩,
  ⟨bitsFrom 44 17148431968464, ⟨832425099533819914248601051254149160983409491219591681584791542386877006511947378, 1263303981440152634571370046845268805543530830518735123286671472141596423675064212, 733548141381366980181603765278597182557672542300073234485267274025853481375370248⟩⟩,
  ⟨bitsFrom 44 4229272459229, ⟨1270414180014199726910542608946281159009785932320261281658273872214176495877687937, 444315483933965494443224956529453962509706044542803477972696386933467505380133422, 1323694497889468416384483440991716775011447407207835810383107124585735715197012948⟩⟩,
  ⟨bitsFrom 44 16000158647360, ⟨1145044057222239823810947307607322811868605121019742128585101216859172153192706765, 768085293030007788147492757887247132542557778939463845319971838868376461052915954, 1102097386638665107083304035970123798060325697948223589262894555232506018516158675⟩⟩,
  ⟨bitsFrom 18 248320, ⟨385682838647403016295593512539411126526632312962654489256361627451696828723922485, 184656269967087800808761355013166600592482869986940930936318387080440434799363615, 213713927528200950914031166194502937950943130018894233123513524936679899546980388⟩⟩]
set_option maxRecDepth 16384 in
theorem arith32 : arithmeticRow 1602185363407337474029102509484794890763738563064952502547635668912625641179613909 443886640048519307039665501095216175063242376082368663934381438340942337 1 1348170423149518596550284103986375689303873267067482183602379223899952283039715554 191640898825389631243119075384318996773850495432209851232297671688044274663545179 chunks32 = true := by decide +kernel

def chunks33 : List Chunk := [
  ⟨bitsFrom 44 2245465319144, ⟨132260991477265592886843186416277606043221095992735426456826855801568151, 131280517031269188273070557299322490969667817909846294404442292722001272, 89050650854002557964678793899928461302593506818794287322168738629126582⟩⟩,
  ⟨bitsFrom 44 7256656756475, ⟨195736620625983027948833467328775986059642247730862655121298341997451562, 149657168352934745601714090412880630381550773353425743482065606709735156, 21481425602407084206732936929629772191684124847617937288828134198588557⟩⟩,
  ⟨bitsFrom 44 11277170550115, ⟨274689658805603649850908271553088098549166108777234147912815078641454019, 237157393735877992417155307308051377185294663751996856375104581569936899, 408764437022167142351704056206546700281558172487441035430926779072287539⟩⟩,
  ⟨bitsFrom 44 1100873982745, ⟨203315545283893793778528924123431685823773119081595941943815843916284087, 436724283734366112330648293666429660648752549015194815079629295811915164, 280273997777827644713604539889840191945993523909700031974707573222606067⟩⟩,
  ⟨bitsFrom 44 6680654016555, ⟨150849381864426463054894045764044968297026622404462405515451469141161686, 212618594163861404593850853515673613669951583214039549064111940098991529, 220009834902331108994564265209116162087201214732661859066746845178901624⟩⟩,
  ⟨bitsFrom 4 8, ⟨340405613026549736825124488953651434003628880324991199747553250736455447, 308786911933603479929492956429255172972961560778695907445890219975600865, 176934306203510284411493153974617940063048448878316582854369715522844222⟩⟩]
set_option maxRecDepth 16384 in
theorem arith33 : arithmeticRow 443886640048519307039665501095216175063242376082368663934381438340942337 30401112255908451958062153352182465168621440040510654266548536410809 0 207158870130898736302882181386730442585725071326540784579758751863451879 220184101984501529437233871586190205409666870837231109484435976739017509 chunks33 = true := by decide +kernel

def chunks34 : List Chunk := [
  ⟨bitsFrom 44 1264861991124, ⟨21955250279393710781253897633776972046683018540605194025797535085844, 21871553042266670192090223281123004296932261115242420809788050743689, 22570293883765023405574669520275943291712572645569345998169683169565⟩⟩,
  ⟨bitsFrom 44 6489683794403, ⟨13399685195007752329840484329459529047333223722261008229006400323797, 4401803220658560466585501563187690787007776172966008501816236497205, 27116235690724341336699152269626348324578824656348147797124941631366⟩⟩,
  ⟨bitsFrom 44 402839846350, ⟨19087485198329335711431462774241840437793624940253863766348085756140, 28457856885102236612245529254531508981898488619669108492017243117114, 2837142725450063982066268213893251164199539659339215117977601161050⟩⟩,
  ⟨bitsFrom 44 2848130235660, ⟨23463945813367047747524849212848721618861872176239980327584223173311, 3765242248868321723732898668425519889973636527936130768706324749178, 22608821001868062662352988930328388077244861353761819601166531225567⟩⟩,
  ⟨bitsFrom 34 10329527960, ⟨3436956495269817287399456431854637990047960469553837720879133682936, 2790511380075524651292065389841912110206056110023618395886183764783, 2520229133675804169040134424867246190578344000672130491593697946042⟩⟩]
set_option maxRecDepth 16384 in
theorem arith34 : arithmeticRow 30401112255908451958062153352182465168621440040510654266548536410809 1763814821066863074846957145055840434171870292051600634924766873 7040736359938465965499679937493035842850940011660938433076144908099 18766402898967674076672700023978455198423236207492307944551291160317 18463883172071942614834138625799147039040078152886995456530565954690 chunks34 = true := by decide +kernel

def chunks35 : List Chunk := [
  ⟨bitsFrom 44 3583762913881, ⟨1114743083226865405822253898930957136664920616339394147987299262, 435331748719721460157264227187596868919960530751454094882385679, 1584083606724260238064751355764864796542893005870122457072296239⟩⟩,
  ⟨bitsFrom 44 15427413954955, ⟨1235786086387926982547873971269550669596861962468690397647799251, 1315366244111428870449408389161499507062007960560147065890613954, 271341246153473501196177613657614203683879617570026557066146927⟩⟩,
  ⟨bitsFrom 44 14377566380771, ⟨458296178149280443730287788370916099856314835330308987210960188, 1452922237969434296458702702082053381720654868977030817775894654, 1004005665504800787017084853624221332328023719130873417065691859⟩⟩,
  ⟨bitsFrom 32 3869453710, ⟨8639599686389573378775789063803059699824387359524105019923527, 1436687230958473620164632487339990496281632244820395216816738444, 554682570679177849524987212906467781855993886544260432105790713⟩⟩]
set_option maxRecDepth 16384 in
theorem arith35 : arithmeticRow 1763814821066863074846957145055840434171870292051600634924766873 28147664192681964048124405387204597106311700884879 0 1055471587488261036347981889228561894182100900321243335102599634 1491570178277428384367595948614093282515626568579969709587752680 chunks35 = true := by decide +kernel

def chunks36 : List Chunk := [
  ⟨bitsFrom 44 1444075369558, ⟨25883126736876752026536101903420430217072626059667, 26411541079715439478327570897986720073403607690464, 846445557593604411147202034222991276729348054429⟩⟩,
  ⟨bitsFrom 44 5092215747034, ⟨10174060050822884788452686134521919804780880468897, 14094445668774146184814442989677976806290173845651, 22778784036099785710710602236788180158902951269198⟩⟩,
  ⟨bitsFrom 31 1716530664, ⟨678712561115482778319782277557608106025111215858, 10481226826110755496808775212502322103101944949520, 8499556792705454790981518117013156878603876609106⟩⟩]
set_option maxRecDepth 16384 in
theorem arith36 : arithmeticRow 28147664192681964048124405387204597106311700884879 719169622883975236608419552140733929 6840795950881883915901173787911746477361943155008 27602638748942979181855697199289725028826673502059 4935873268438424069108786223970438967087870178703 chunks36 = true := by decide +kernel

def chunks37 : List Chunk := [
  ⟨bitsFrom 44 184926399383, ⟨410113948968552562053525967480960629, 415646437135167152057996516504638761, 661181612403883402547447066104886829⟩⟩,
  ⟨bitsFrom 33 5081337780, ⟨209571435754057732712753237829789214, 156813185171315031276385993852167377, 170609522644789175687085044226074971⟩⟩]
set_option maxRecDepth 16384 in
theorem arith37 : arithmeticRow 719169622883975236608419552140733929 152704233126867767332789 0 265935678583039411098147795180227993 242683366762232493567404209076311108 chunks37 = true := by decide +kernel

end BinaryECPP


namespace BinaryECPP

theorem link37 : Nat.Prime 719169622883975236608419552140733929 :=
  row_prime chunks37 BinarySource.terminalPrime_152704233126867767332789 arith37

theorem link36 : Nat.Prime 28147664192681964048124405387204597106311700884879 :=
  row_prime chunks36 link37 arith36

theorem link35 : Nat.Prime 1763814821066863074846957145055840434171870292051600634924766873 :=
  row_prime chunks35 link36 arith35

theorem link34 : Nat.Prime 30401112255908451958062153352182465168621440040510654266548536410809 :=
  row_prime chunks34 link35 arith34

theorem link33 : Nat.Prime 443886640048519307039665501095216175063242376082368663934381438340942337 :=
  row_prime chunks33 link34 arith33

theorem link32 : Nat.Prime 1602185363407337474029102509484794890763738563064952502547635668912625641179613909 :=
  row_prime chunks32 link33 arith32

theorem link31 : Nat.Prime 523914613834199354007516520601527929279742208790997423539150733238338911139970725657 :=
  row_prime chunks31 link32 arith31

theorem link30 : Nat.Prime 16241353028860179974233012138647365807672001717794986891957558945426572430328088329929 :=
  row_prime chunks30 link31 arith30

theorem link29 : Nat.Prime 32417740645604919228569092228740142152113315768869087445905485499672579193397144167289257 :=
  row_prime chunks29 link30 arith29

theorem link28 : Nat.Prime 502483706998002112082477798124376140259013836807149820983654365876818322839534542309495265393152861143 :=
  row_prime chunks28 link29 arith28

theorem link27 : Nat.Prime 86746218479424910843122001441688285043487144707652586926222861090590373727169036366792539544098264267752912933 :=
  row_prime chunks27 link28 arith27

theorem link26 : Nat.Prime 15614319326296483951761960259503891307827686047377465646555076090814327141151769233668420000281400795401485750711 :=
  row_prime chunks26 link27 arith26

theorem link25 : Nat.Prime 2007792789852181697907950648286891036685770615215816464261174882807562562738826768247334141119549748239699482596678535837669 :=
  row_prime chunks25 link26 arith25

theorem link24 : Nat.Prime 490971594280923547134524895877538325873881545850569247455177877574092844524749087138041124735245767051088521337158290506371856019 :=
  row_prime chunks24 link25 arith24

theorem link23 : Nat.Prime 883257898111381461295010287683691448247112900985174076171865001754410450409161147604638689013840253869479166550965469588963048650263 :=
  row_prime chunks23 link24 arith23

theorem link22 : Nat.Prime 2649773694334144383885030863051074344741338702955522228515595005260087917992739231732626076707575408892886389510849842501964158576657 :=
  row_prime chunks22 link23 arith22

theorem link21 : Nat.Prime 2008528460305281442984853394192714353313934736840285849214821013987064787290348691778831054097419224394457268876271189790909781267657393 :=
  row_prime chunks21 link22 arith21

theorem link20 : Nat.Prime 120029904598804792544866884006950970761136068759100853895557685029544817272600223015535824832320913142934629070752062900151340156594768597122614592267753 :=
  row_prime chunks20 link21 arith20

theorem link19 : Nat.Prime 2321138295131687078232635802926417872578849297663492312632294513101337676417542938458452066534688253578240308271440752074244547849198789916936682771307158357 :=
  row_prime chunks19 link20 arith19

theorem link18 : Nat.Prime 840325181015105665594865566919791254962947552085909914844230843652141444101295372756474917446159420367097134752993003124365206400988124394151572900540189475692922807 :=
  row_prime chunks18 link19 arith18

theorem link17 : Nat.Prime 663936471796575606326475631635822395652573557281051368395878115146085598634779737149416224771716094614413119706875057485418960899609092414812417621847318746921741583207387191 :=
  row_prime chunks17 link18 arith17

theorem link16 : Nat.Prime 98262597825893189736318393482101714556580886477595602522589961041620668597947401098113616552444908263436426918197718799741330284998727282640296184147926838645370992242087544181 :=
  row_prime chunks16 link17 arith16

theorem link15 : Nat.Prime 130885780304089728728776100118159483789365740788157342560089828107438730572465938262687337559351631781035206985758936650196074001825325543311680361834134616614117424790598138992297 :=
  row_prime chunks15 link16 arith15

theorem link14 : Nat.Prime 9637984897026376151227224004169663589279879623047153276419051117134847687182289889201708502422827942675122504493386896472600419841722739224774415686899535803259400017367047553269970922193 :=
  row_prime chunks14 link15 arith14

theorem link13 : Nat.Prime 5931273733539414041722141015510035990824373599300956409227942571791488075778104291554066622642025780401905701463506218131019703896655371432954428189097890053309025879483145540449816887107024743 :=
  row_prime chunks13 link14 arith13

theorem link12 : Nat.Prime 1740879861883312519027848327828429467350008378234453078503277318407289658923709904310027299238009597896171843829935615675891007357585699178822962216904564997211802042641833675374332459304360594866799830661 :=
  row_prime chunks12 link13 arith12

theorem link11 : Nat.Prime 32295062317797330540485614329545195048810005424627339059314297533773630462693742434855316428164316050572087161081560296150796258745373545797925451821491750850963600563494685444612872362320851806438562945299981 :=
  row_prime chunks11 link12 arith11

theorem link10 : Nat.Prime 141423763272965968196958463205443239498217203757022154514161401610772091907749778881343126588221056384545596745327234563086628586761962071190459698802226981655882716851906418377891116030400768357503174826095690300155969 :=
  row_prime chunks10 link11 arith10

theorem link9 : Nat.Prime 1414237632729659681969584632054432394982172037570221545141614016107720919077497788813431265882210563845455967519434360483253230758875568959265924871788795259697128992236693013888791418160178123631935357523743510806001397 :=
  row_prime chunks9 link10 arith9

theorem link8 : Nat.Prime 421514897766152258485571577893227477857406926605724653908051741063494692959822329561426587416767565164315700067846291189855526524487872058787665054747843786184157226306430870250440754504446537382878122610009904727538663865039901949 :=
  row_prime chunks8 link9 arith8

theorem link7 : Nat.Prime 87642592349473739635128997892847345477703233226624747739014681007039561551911368970365612087119247273087323915954196396619695461807733909116049558398772814901441951952098812876887705048753283698552983192737849528503811760946441679821546693 :=
  row_prime chunks7 link8 arith7

theorem link6 : Nat.Prime 94128144183334796368128543736918049043053272485394979071701767401560489106752810274172667381566071571295785885734806929958868005118557775869564438283653785981340759619116736876940476033393399930417429854213748212326112299360527413193679738431 :=
  row_prime chunks6 link7 arith6

theorem link5 : Nat.Prime 19013885125033628866361965834857445906696761042049785772483757015115218799564067675382878811076346457401748748918430999851442554054281912705575484547924717286701464002854105490922020109153122713540785836422052468507620015725002649108112795596513 :=
  row_prime chunks5 link6 arith5

theorem link4 : Nat.Prime 4506290774632970041327785902861214679887132366965799228078650412582306855496684039065742278225094110404214453493668146964796127308330430483777055610226048457614916538088452206302731805890399372265644087955166627132542715990609152999341024902158989 :=
  row_prime chunks4 link5 arith4

theorem link3 : Nat.Prime 1045671255381256799179988735401236282823769404357312813477966592288486558897439041213088298435298413036966751289845212498740045763174421517468400759344018045234939979833048074640578478781337180460051023818596485555957937956178045555818459084661220740859 :=
  row_prime chunks3 link4 arith3

theorem link2 : Nat.Prime 6797908831233550451469106768843437074637324897726890600420260816467451119392251206926287028127874983153320850135283726454309037451044161969257242474165850734089450908460819476017198797619297286139746153600082316337783590732130178127610119731057759662668431 :=
  row_prime chunks2 link3 arith2

theorem link1 : Nat.Prime 13888127742210143572351385128747141943484054766056037496658592848043002636918369215750404398465248590582234496826384653146153363514084430002415062319117187563935541300377205792706800960845569382703209230327605803391645466195027110077183244023901025026188412607 :=
  row_prime chunks1 link2 arith1

theorem link0 : Nat.Prime 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313 :=
  row_prime chunks0 link1 arith0

end BinaryECPP


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  BinarySource.conditional_mass BinaryECPP.link0
