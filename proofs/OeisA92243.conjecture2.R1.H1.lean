import OMAReductions.R_OeisA92243_conjecture2_R1
import Mathlib

-- Source module Sieve
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/- Adapted from leanprover/hex-primality, revision e89daa43f1c6f2038a59674598e2a5097e64c3df.
Changes: Mathlib primality bridge, locally scoped declarations, explicit fast readback. -/

/-!
The kernel-reducible bitset sieve over the residues coprime to `6`.

The sieve state is a single `Nat` whose bit `t` names the number
`numOfIndex t` (`0 ↦ 1, 1 ↦ 5, 2 ↦ 7, 3 ↦ 11, …`). Marking a candidate
`p = numOfIndex s` clears the union of two arithmetic progressions of
index step `2p` (the multiples of `p` coprime to `6` step by `6p` in
value), with each progression's mask built by at least 32 doubling rounds.
The depth grows with the logarithm of the width when more coverage is needed.
The sieve definitions are `@[expose]` and structurally recursive:
generating and verifying the committed prime table is a kernel
computation, which is the point of this module (see the SPEC's "Initial
segments"); `sqrtBound` is data because core `Nat.sqrt` is defined by
well-founded recursion and does not kernel-reduce.

`sieve_prime_iff` proves exact primality at represented positive indices.
The original `sieve_testBit_iff` signature remains available to table clients.
-/

namespace OMA.PrimeGapSieve

open Nat

theorem exists_prime_le_sqrt {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n) :
    ∃ q, Nat.Prime q ∧ q ∣ n ∧ q * q ≤ n := by
  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n,
    by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hc⟩

/-- The number named by sieve index `t`: the `t`-th member of
`1, 5, 7, 11, 13, 17, …`, the residues coprime to `6`. -/
def numOfIndex (t : Nat) : Nat := 3 * t + 1 + t % 2

/-- The sieve index of a residue coprime to `6`
(`numOfIndex_indexOfNum` is the round trip). -/
def indexOfNum (n : Nat) : Nat := n / 3

/-- The number of sieve indices representing values below `bound`. -/
def indexWidth (bound : Nat) : Nat :=
  2 * (bound / 6) + if bound % 6 ≥ 2 then 1 else 0

/-! Index arithmetic. -/

theorem numOfIndex_lt_iff {t bound : Nat} :
    numOfIndex t < bound ↔ t < indexWidth bound := by
  unfold numOfIndex indexWidth
  split <;> omega

theorem numOfIndex_lt_numOfIndex {s t : Nat} :
    numOfIndex s < numOfIndex t ↔ s < t := by
  unfold numOfIndex
  omega

theorem numOfIndex_mod6 (t : Nat) :
    numOfIndex t % 6 = 1 ∨ numOfIndex t % 6 = 5 := by
  unfold numOfIndex
  omega

theorem numOfIndex_indexOfNum {n : Nat}
    (h : n % 6 = 1 ∨ n % 6 = 5) : numOfIndex (indexOfNum n) = n := by
  unfold numOfIndex indexOfNum
  omega

theorem indexOfNum_numOfIndex (t : Nat) :
    indexOfNum (numOfIndex t) = t := by
  unfold numOfIndex indexOfNum
  omega

theorem numOfIndex_add_two (t : Nat) :
    numOfIndex (t + 2) = numOfIndex t + 6 := by
  unfold numOfIndex
  omega

/-- Residues coprime to `6` are closed under multiplication. -/
theorem mod6_mul {a b : Nat} (ha : a % 6 = 1 ∨ a % 6 = 5)
    (hb : b % 6 = 1 ∨ b % 6 = 5) : a * b % 6 = 1 ∨ a * b % 6 = 5 := by
  rw [Nat.mul_mod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rw [ha, hb] <;> decide

/-- A divisor of a residue coprime to `6` is coprime to `6`. -/
theorem mod6_of_dvd {d n : Nat} (hdvd : d ∣ n)
    (hn : n % 6 = 1 ∨ n % 6 = 5) : d % 6 = 1 ∨ d % 6 = 5 := by
  obtain ⟨e, rfl⟩ := hdvd
  -- d odd: an even d makes the product even.
  have hodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have : d * e = 2 * (k * e) := by
        rw [hk, Nat.mul_assoc]
      omega
    · exact h
  -- 3 ∤ d: a multiple of three makes the product a multiple of three.
  have h3 : d % 3 ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
    have : d * e = 3 * (k * e) := by
      rw [hk, Nat.mul_assoc]
    omega
  omega

/-! The doubling-round mask. -/

/-- Union a mask with its own shifts by `step · 2^i` for `i < r`, truncating
to `width` bits every round: after `r` rounds the mask covers `2^r`
progression terms per seed bit within the width. Truncating (and skipping
shifts that alone exceed the width) keeps every intermediate below
`2^width`; an untruncated round at the 32-round budget would materialise
numbers of `step · 2^31` bits. -/
def doubleRounds (step width : Nat) : Nat → Nat → Nat
  | 0, m => m
  | r + 1, m =>
      doubleRounds step width r
        (if step * 2 ^ r < width then
          (m ||| (m <<< (step * 2 ^ r))) % 2 ^ width
        else m)

/-- The marking mask: progression start `start`, index step `step`,
truncated to `width` bits, with enough rounds to cover that width. -/
def markMask (start step width : Nat) : Nat :=
  doubleRounds step width (max 32 (width.log2 + 1)) ((1 <<< start) % 2 ^ width)

theorem testBit_doubleRounds {step width : Nat} :
    ∀ (r m i : Nat), m < 2 ^ width →
      ((doubleRounds step width r m).testBit i = true ↔
        i < width ∧
          ∃ k, k < 2 ^ r ∧ ∃ j, m.testBit j = true ∧ i = j + step * k) := by
  intro r
  induction r with
  | zero =>
      intro m i hm
      constructor
      · intro h
        replace h : m.testBit i = true := h
        have hi : i < width := by
          rcases Nat.lt_or_ge i width with h' | h'
          · exact h'
          · exfalso
            have : m < 2 ^ i := by
              have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'
              omega
            rw [Nat.testBit_lt_two_pow this] at h
            cases h
        exact ⟨hi, 0, by omega, i, h, by omega⟩
      · rintro ⟨_, k, hk, j, hj, rfl⟩
        have hk0 : k = 0 := by omega
        subst hk0
        have e : j + step * 0 = j := by omega
        rw [e]
        exact hj
  | succ r ih =>
      intro m i hm
      have hm' : (if step * 2 ^ r < width then
          (m ||| (m <<< (step * 2 ^ r))) % 2 ^ width
        else m) < 2 ^ width := by
        split
        · exact Nat.mod_lt _ (Nat.two_pow_pos width)
        · exact hm
      show ((doubleRounds step width r _).testBit i = true ↔ _)
      rw [ih _ i hm']
      have hp2 : (2 : Nat) ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ]
        omega
      constructor
      · rintro ⟨hi, k, hk, j, hj, rfl⟩
        refine ⟨hi, ?_⟩
        split at hj
        · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_or,
            Bool.or_eq_true] at hj
          obtain ⟨_, hj | hj⟩ := hj
          · exact ⟨k, by omega, j, hj, rfl⟩
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true,
              decide_eq_true_iff] at hj
            obtain ⟨hge, hj'⟩ := hj
            have hd : step * (k + 2 ^ r) = step * k + step * 2 ^ r :=
              Nat.mul_add step k (2 ^ r)
            exact ⟨k + 2 ^ r, by omega, j - step * 2 ^ r, hj', by omega⟩
        · exact ⟨k, by omega, j, hj, rfl⟩
      · rintro ⟨hi, k, hk, j, hj, rfl⟩
        have hjw : j < width := by
          rcases Nat.lt_or_ge j width with h' | h'
          · exact h'
          · exfalso
            have : m < 2 ^ j := by
              have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'
              omega
            rw [Nat.testBit_lt_two_pow this] at hj
            cases hj
        refine ⟨hi, ?_⟩
        by_cases hsmall : k < 2 ^ r
        · refine ⟨k, hsmall, j, ?_, rfl⟩
          split
          · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_or,
              Bool.or_eq_true]
            exact ⟨decide_eq_true hjw ▸ rfl, Or.inl hj⟩
          · exact hj
        · have hd : step * k = step * (k - 2 ^ r) + step * 2 ^ r := by
            rw [← Nat.mul_add]
            congr 1
            omega
          refine ⟨k - 2 ^ r, by omega, j + step * 2 ^ r, ?_, by omega⟩
          have hjd : j + step * 2 ^ r < width := by
            have hkpos : 1 ≤ k - 2 ^ r + 1 := by omega
            omega
          split
          · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_or,
              Bool.or_eq_true]
            refine ⟨decide_eq_true hjd ▸ rfl, Or.inr ?_⟩
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
            refine ⟨by omega, ?_⟩
            have e : j + step * 2 ^ r - step * 2 ^ r = j := by omega
            rw [e]
            exact hj
          · -- The shift alone exceeds the width, but the target bit sits
            -- below it: impossible.
            rename_i hbig
            exfalso
            omega

theorem testBit_one_shiftLeft {start j : Nat} :
    (1 <<< start).testBit j = true ↔ j = start := by
  have h : (1 : Nat) <<< start = 2 ^ start := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h, Nat.testBit_two_pow, decide_eq_true_iff]
  omega

/-- The mask covers exactly the in-range progression indices. -/
theorem testBit_markMask {start step width i : Nat}
    (hstep : 0 < step) :
    (markMask start step width).testBit i = true ↔
      i < width ∧ ∃ k, i = start + step * k := by
  unfold markMask
  have hwidth : width ≤ 2 ^ (max 32 (width.log2 + 1)) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  rw [testBit_doubleRounds (max 32 (width.log2 + 1)) _ i (Nat.mod_lt _ (Nat.two_pow_pos width))]
  constructor
  · rintro ⟨hi, k, hk, j, hj, rfl⟩
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hj
    obtain ⟨_, hj⟩ := hj
    rw [testBit_one_shiftLeft] at hj
    subst hj
    exact ⟨hi, k, rfl⟩
  · rintro ⟨hlt, k, rfl⟩
    refine ⟨hlt, k, ?_, start, ?_, rfl⟩
    · -- The width-selected depth covers every in-range progression term.
      have hk : step * k < 2 ^ (max 32 (width.log2 + 1)) := by omega
      have : k ≤ step * k := Nat.le_mul_of_pos_left k hstep
      omega
    · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true]
      exact ⟨decide_eq_true (show start < width by omega) ▸ rfl,
        testBit_one_shiftLeft.mpr rfl⟩

/-! Marking one candidate. -/

/-- Clear the multiples of `p = numOfIndex s` at or above `p²`: the union
of the two progressions of index step `2p` starting at the indices of
`p · numOfIndex s` and `p · numOfIndex (s + 1)` (the two residue classes
of the cofactor). `Nat` has no complement, so clearing is and-with-xor
against the all-ones width mask. -/
def markCandidate (width state s : Nat) : Nat :=
  state &&&
    ((2 ^ width - 1) ^^^
      (markMask (indexOfNum (numOfIndex s * numOfIndex s))
          (2 * numOfIndex s) width |||
        markMask (indexOfNum (numOfIndex s * numOfIndex (s + 1)))
          (2 * numOfIndex s) width))

theorem testBit_clear {width state mask t : Nat} (ht : t < width) :
    (state &&& ((2 ^ width - 1) ^^^ mask)).testBit t =
      (state.testBit t && !(mask.testBit t)) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true ht]
  cases state.testBit t <;> cases mask.testBit t <;> rfl

/-- One progression pair marks exactly the represented multiples of
`p = numOfIndex s` at or above `p²`: the bridging lemma between mask
membership and divisibility. -/
theorem mem_markPair_iff {width s t : Nat}
    (ht : t < width) :
    ((markMask (indexOfNum (numOfIndex s * numOfIndex s))
          (2 * numOfIndex s) width |||
        markMask (indexOfNum (numOfIndex s * numOfIndex (s + 1)))
          (2 * numOfIndex s) width).testBit t = true) ↔
      numOfIndex s ∣ numOfIndex t ∧
        numOfIndex s * numOfIndex s ≤ numOfIndex t := by
  have hp0 : 0 < numOfIndex s := by
    unfold numOfIndex
    omega
  have hstep : 0 < 2 * numOfIndex s := by omega
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_markMask hstep,
    testBit_markMask hstep]
  -- The generic direction: index of `p · numOfIndex u` for `u = base + 2k`.
  have index_eq : ∀ (base k : Nat),
      indexOfNum (numOfIndex s * numOfIndex base) + 2 * numOfIndex s * k =
        indexOfNum (numOfIndex s * numOfIndex (base + 2 * k)) := by
    intro base k
    have e0 : numOfIndex (base + 2 * k) = numOfIndex base + 6 * k := by
      unfold numOfIndex
      omega
    rw [e0, Nat.mul_add]
    have e1 : numOfIndex s * (6 * k) = 6 * (numOfIndex s * k) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e2 : 2 * numOfIndex s * k = 2 * (numOfIndex s * k) := by
      simp [Nat.mul_assoc]
    rw [e1]
    unfold indexOfNum
    omega
  have value_of_index : ∀ (base k : Nat),
      numOfIndex (indexOfNum (numOfIndex s * numOfIndex base) +
          2 * numOfIndex s * k) =
        numOfIndex s * numOfIndex (base + 2 * k) := by
    intro base k
    rw [index_eq base k]
    exact numOfIndex_indexOfNum
      (mod6_mul (numOfIndex_mod6 s) (numOfIndex_mod6 (base + 2 * k)))
  constructor
  · rintro (⟨_, k, rfl⟩ | ⟨_, k, rfl⟩)
    · rw [value_of_index s k]
      refine ⟨⟨numOfIndex (s + 2 * k), rfl⟩, ?_⟩
      have hmono : numOfIndex s ≤ numOfIndex (s + 2 * k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have e : s + 2 * 0 = s := by omega
          rw [e]
        · exact Nat.le_of_lt (numOfIndex_lt_numOfIndex.mpr (by omega))
      exact Nat.mul_le_mul_left _ hmono
    · rw [value_of_index (s + 1) k]
      refine ⟨⟨numOfIndex (s + 1 + 2 * k), rfl⟩, ?_⟩
      have hmono : numOfIndex s ≤ numOfIndex (s + 1 + 2 * k) :=
        Nat.le_of_lt (numOfIndex_lt_numOfIndex.mpr (by omega))
      exact Nat.mul_le_mul_left _ hmono
  · rintro ⟨⟨m, hm⟩, hsq⟩
    -- The cofactor is coprime to 6 and at least p, so it is
    -- `numOfIndex (s + j)`; the parity of `j` selects the progression.
    have hmmod : m % 6 = 1 ∨ m % 6 = 5 :=
      mod6_of_dvd ⟨numOfIndex s, by rw [hm, Nat.mul_comm]⟩
        (numOfIndex_mod6 t)
    have hmval : numOfIndex (indexOfNum m) = m := numOfIndex_indexOfNum hmmod
    have hmge : numOfIndex s ≤ m := by
      rcases Nat.le_total (numOfIndex s) m with h | h
      · exact h
      · have h2 := Nat.mul_le_mul_left (numOfIndex s) h
        have heq : numOfIndex s * m = numOfIndex s * numOfIndex s := by omega
        have := Nat.eq_of_mul_eq_mul_left hp0 heq
        omega
    have hu : s ≤ indexOfNum m := by
      rcases Nat.lt_or_ge (indexOfNum m) s with h | h
      · exfalso
        have := numOfIndex_lt_numOfIndex.mpr h
        omega
      · exact h
    have hteq : t = indexOfNum (numOfIndex s * m) := by
      rw [← hm, indexOfNum_numOfIndex]
    obtain ⟨j, hj⟩ : ∃ j, indexOfNum m = s + j := ⟨indexOfNum m - s, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      left
      refine ⟨ht, k, ?_⟩
      have hmeq : m = numOfIndex (s + 2 * k) := by
        rw [← hmval, hj]
      rw [hteq, hmeq, ← index_eq s k]
    · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      right
      refine ⟨ht, k, ?_⟩
      have hmeq : m = numOfIndex (s + 1 + 2 * k) := by
        rw [← hmval, hj, hk]
        congr 1
        omega
      rw [hteq, hmeq, ← index_eq (s + 1) k]

/-! The fold. -/

/-- Mark the candidates `s, s + 1, …` for `count` steps, unconditionally:
marking multiples at or above the square of any coprime-to-6 value only
ever clears composites, and the unguarded fold removes an entire
invariant from the proof (restricting to unmarked candidates is a later,
separately provable optimization). -/
def sieveGoRange (width : Nat) : Nat → Nat → Nat → Nat
  | _, 0, state => state
  | s, count + 1, state =>
      sieveGoRange width (s + 1) count (markCandidate width state s)

/-- All candidate bits except index `0`, which names the non-prime `1`. -/
def sieveInit (width : Nat) : Nat := 2 ^ width - 2

/-- The sieve over values below `bound`, marking candidates up to
`sqrtBound`. `sqrtBound` is data (rather than `Nat.sqrt bound`) because
core `Nat.sqrt` does not kernel-reduce; correctness only needs
`bound ≤ sqrtBound²`. -/
def sieve (bound sqrtBound : Nat) : Nat :=
  sieveGoRange (indexWidth bound) 1 (indexWidth (sqrtBound + 1) - 1)
    (sieveInit (indexWidth bound))

/-- The fold-splitting lemma the batched replay elaborator stands on. -/
theorem sieveGoRange_add (width s a b state : Nat) :
    sieveGoRange width s (a + b) state =
      sieveGoRange width (s + a) b (sieveGoRange width s a state) := by
  induction a generalizing s state with
  | zero =>
      rw [Nat.zero_add, Nat.add_zero]
      rfl
  | succ a ih =>
      have e1 : a + 1 + b = (a + b) + 1 := by omega
      have e2 : s + (a + 1) = (s + 1) + a := by omega
      rw [e1, e2]
      show sieveGoRange width (s + 1) (a + b) (markCandidate width state s) = _
      rw [ih]
      rfl

theorem sieveGoRange_testBit {width : Nat} :
    ∀ (count s0 state t : Nat), t < width →
      ((sieveGoRange width s0 count state).testBit t = true ↔
        state.testBit t = true ∧
          ∀ s, s0 ≤ s → s < s0 + count →
            ¬ (numOfIndex s ∣ numOfIndex t ∧
                numOfIndex s * numOfIndex s ≤ numOfIndex t)) := by
  intro count
  induction count with
  | zero =>
      intro s0 state t ht
      constructor
      · intro h
        exact ⟨h, fun s h1 h2 => by omega⟩
      · intro h
        exact h.1
  | succ count ih =>
      intro s0 state t ht
      show ((sieveGoRange width (s0 + 1) count
          (markCandidate width state s0)).testBit t = true ↔ _)
      rw [ih (s0 + 1) (markCandidate width state s0) t ht]
      constructor
      · rintro ⟨hstate', hrest⟩
        unfold markCandidate at hstate'
        rw [testBit_clear ht, Bool.and_eq_true, Bool.not_eq_true'] at hstate'
        obtain ⟨hstate, hmark⟩ := hstate'
        refine ⟨hstate, ?_⟩
        intro s h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
        · intro hcontra
          have hbit := (mem_markPair_iff ht).mpr hcontra
          rw [hbit] at hmark
          cases hmark
        · exact hrest s h1' (by omega)
      · rintro ⟨hstate, hall⟩
        refine ⟨?_, ?_⟩
        · unfold markCandidate
          rw [testBit_clear ht, Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨hstate, ?_⟩
          rcases hbit : (markMask (indexOfNum (numOfIndex s0 * numOfIndex s0))
              (2 * numOfIndex s0) width |||
            markMask (indexOfNum (numOfIndex s0 * numOfIndex (s0 + 1)))
              (2 * numOfIndex s0) width).testBit t with _ | _
          · rfl
          · exfalso
            exact hall s0 (Nat.le_refl _) (by omega)
              ((mem_markPair_iff ht).mp hbit)
        · intro s h1 h2
          exact hall s (by omega) (by omega)

theorem testBit_sieveInit {w t : Nat} (hw : 1 ≤ w) :
    (sieveInit w).testBit t = (decide (0 < t) && decide (t < w)) := by
  unfold sieveInit
  have h2 : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    have e : (w - 1) + 1 = w := by omega
    calc (2 : Nat) ^ w = 2 ^ ((w - 1) + 1) := by rw [e]
      _ = 2 ^ (w - 1) * 2 := Nat.pow_succ ..
      _ = 2 * 2 ^ (w - 1) := Nat.mul_comm ..
  match t with
  | 0 =>
      rw [Nat.testBit_zero]
      have hmod : (2 ^ w - 2) % 2 = 0 := by omega
      rw [hmod]
      simp
  | t + 1 =>
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ w - 2) / 2 = 2 ^ (w - 1) - 1 := by omega
      rw [hdiv, Nat.testBit_two_pow_sub_one]
      by_cases hlt : t < w - 1
      · rw [decide_eq_true hlt, decide_eq_true (show 0 < t + 1 by omega),
          decide_eq_true (show t + 1 < w by omega)]
        rfl
      · rw [decide_eq_false hlt, decide_eq_false (show ¬ t + 1 < w by omega)]
        cases decide (0 < t + 1) <;> rfl

/-- Exact sieve correctness within the represented range and above index zero.
The square bound makes the marking loop complete. -/
theorem sieve_prime_iff {bound sqrtBound t : Nat}
    (hsqrt : bound ≤ sqrtBound * sqrtBound) (ht : 0 < t)
    (hrange : numOfIndex t < bound) :
    (sieve bound sqrtBound).testBit t = true ↔ Nat.Prime (numOfIndex t) := by
  have htw : t < indexWidth bound := numOfIndex_lt_iff.mp hrange
  have hw1 : 1 ≤ indexWidth bound := by omega
  have hnt5 : 5 ≤ numOfIndex t := by
    unfold numOfIndex
    omega
  unfold sieve
  rw [sieveGoRange_testBit _ 1 _ t htw, testBit_sieveInit hw1,
    decide_eq_true ht, decide_eq_true htw]
  simp only [Bool.true_and, true_and]
  constructor
  · intro hall
    -- No represented candidate divides below its square; a composite
    -- would have a prime divisor at most the square root.
    by_cases hp : Nat.Prime (numOfIndex t)
    · exact hp
    exfalso
    obtain ⟨q, hq, hqdvd, hqsq⟩ :=
      exists_prime_le_sqrt (by omega) hp
    have hq6 : q % 6 = 1 ∨ q % 6 = 5 :=
      mod6_of_dvd hqdvd (numOfIndex_mod6 t)
    have hq5 : 5 ≤ q := by
      have h2 := hq.two_le
      omega
    have hqval : numOfIndex (indexOfNum q) = q := numOfIndex_indexOfNum hq6
    have hs1 : 1 ≤ indexOfNum q := by
      rcases Nat.eq_zero_or_pos (indexOfNum q) with h0 | h
      · exfalso
        rw [h0] at hqval
        unfold numOfIndex at hqval
        omega
      · exact h
    have hsrange : indexOfNum q < 1 + (indexWidth (sqrtBound + 1) - 1) := by
      -- q ≤ sqrtBound from q² ≤ n_t < bound ≤ sqrtBound².
      have hqle : q ≤ sqrtBound := by
        rcases Nat.le_total q sqrtBound with h | h
        · exact h
        · have := Nat.mul_le_mul h h
          omega
      have : numOfIndex (indexOfNum q) < sqrtBound + 1 := by omega
      have hlt := numOfIndex_lt_iff.mp this
      have hwidth1 : 1 ≤ indexWidth (sqrtBound + 1) := by omega
      omega
    exact hall (indexOfNum q) hs1 hsrange (by rw [hqval]; exact ⟨hqdvd, by omega⟩)
  · intro hp s hs1 hs2 ⟨hdvd, hsq⟩
    have hps := hp.eq_one_or_self_of_dvd (numOfIndex s) hdvd
    have hp5 : 5 ≤ numOfIndex s := by
      unfold numOfIndex
      omega
    rcases hps with h1 | h1
    · omega
    · rw [h1] at hsq
      have := Nat.mul_le_mul_left (numOfIndex t) hnt5
      have h5 : numOfIndex t * 5 ≤ numOfIndex t * numOfIndex t := by
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- Compatibility form of sieve correctness for the original mask range. -/
theorem sieve_testBit_iff {bound sqrtBound t : Nat}
    (_hmask : indexWidth bound ≤ 2 ^ 32)
    (hsqrt : bound ≤ sqrtBound * sqrtBound) (ht : 0 < t)
    (hrange : numOfIndex t < bound) :
    (sieve bound sqrtBound).testBit t = true ↔ Nat.Prime (numOfIndex t) :=
  sieve_prime_iff hsqrt ht hrange

/-! Reading the final state back into a value list. -/

/-- Collect the represented values with set bits over `fuel` indices
starting at `t0`, ascending. -/
def bitsToListGo (state : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | t, fuel + 1 =>
      if state.testBit t then
        numOfIndex t :: bitsToListGo state (t + 1) fuel
      else bitsToListGo state (t + 1) fuel

namespace Sieve

/-- Read a bounded word, translating its bit indices to sieve indices. -/
def readBits (word start : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | bit, fuel + 1 =>
      if word.testBit bit then
        numOfIndex (start + bit) :: readBits word start (bit + 1) fuel
      else readBits word start (bit + 1) fuel

theorem readBits_eq (state start width : Nat) : ∀ bit fuel,
    bit + fuel ≤ width →
    readBits ((state >>> start) % 2 ^ width) start bit fuel =
      bitsToListGo state (start + bit) fuel := by
  intro bit fuel
  induction fuel generalizing bit with
  | zero => intro _; rfl
  | succ fuel ih =>
      intro h
      have hb : bit < width := by omega
      simp only [readBits, bitsToListGo, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, decide_eq_true hb, Bool.true_and]
      rw [ih (bit + 1) (by omega)]
      simp only [Nat.add_assoc]

theorem bitsToListGo_add (state : Nat) : ∀ a start b,
    bitsToListGo state start (a + b) =
      bitsToListGo state start a ++ bitsToListGo state (start + a) b := by
  intro a
  induction a with
  | zero => intros; simp [bitsToListGo]
  | succ a ih =>
      intro start b
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [bitsToListGo]
      split <;> simp only [ih, List.cons_append, Nat.add_assoc, Nat.add_comm 1 a]

/-- Read at most 64 bits per word. Each large-integer shift supplies a whole
word, instead of copying the large integer once per candidate bit.
Completeness requires `count ≤ 64 * fuel`; less fuel returns only a prefix.
Use `bitsToListFast` to supply enough fuel automatically. -/
def readChunks (state : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, start, count =>
      if count = 0 then [] else
        let size := min 64 count
        readBits ((state >>> start) % 2 ^ 64) start 0 size ++
          readChunks state fuel (start + size) (count - size)

theorem readChunks_eq (state : Nat) : ∀ fuel start count,
    count ≤ 64 * fuel → readChunks state fuel start count = bitsToListGo state start count := by
  intro fuel
  induction fuel with
  | zero =>
      intro start count h
      have : count = 0 := by omega
      subst count
      rfl
  | succ fuel ih =>
      intro start count h
      by_cases hc : count = 0
      · subst count; simp [readChunks, bitsToListGo]
      · rw [readChunks, if_neg hc]
        dsimp only
        rw [readBits_eq state start 64 0 (min 64 count) (by omega),
          Nat.add_zero, ih (start + min 64 count) (count - min 64 count) (by
            rw [Nat.mul_succ] at h
            omega), ← bitsToListGo_add]
        congr 1
        omega

end Sieve

/-- Compiled readback in 64-bit chunks, equal to the structural bit scan at
every state, starting index, and length. -/
def bitsToListFast (state start count : Nat) : List Nat :=
  Sieve.readChunks state (count / 64 + 1) start count

/-- Chunking changes only runtime readback, not its exact list or order. -/
theorem bitsToListGo_eq_fast : @bitsToListGo = @bitsToListFast := by
  funext state start count
  symm
  apply Sieve.readChunks_eq
  omega

/-- The represented values with set bits below `bound`, ascending,
starting from index `1` (index `0` names the non-prime `1`). -/
def bitsToList (state bound : Nat) : List Nat :=
  bitsToListGo state 1 (indexWidth bound - 1)

theorem mem_bitsToListGo {state : Nat} :
    ∀ (fuel t0 n : Nat),
      n ∈ bitsToListGo state t0 fuel ↔
        ∃ t, t0 ≤ t ∧ t < t0 + fuel ∧ state.testBit t = true ∧
          numOfIndex t = n := by
  intro fuel
  induction fuel with
  | zero =>
      intro t0 n
      constructor
      · intro h
        cases h
      · rintro ⟨t, h1, h2, _, _⟩
        omega
  | succ fuel ih =>
      intro t0 n
      unfold bitsToListGo
      by_cases hbit : state.testBit t0 = true
      · rw [if_pos hbit]
        constructor
        · intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨t0, Nat.le_refl _, by omega, hbit, rfl⟩
          · obtain ⟨t, h1, h2, h3, h4⟩ := (ih (t0 + 1) n).mp h'
            exact ⟨t, by omega, by omega, h3, h4⟩
        · rintro ⟨t, h1, h2, h3, h4⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
          · subst h4
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _
              ((ih (t0 + 1) n).mpr ⟨t, by omega, by omega, h3, h4⟩)
      · rw [if_neg hbit]
        rw [ih (t0 + 1) n]
        constructor
        · rintro ⟨t, h1, h2, h3, h4⟩
          exact ⟨t, by omega, by omega, h3, h4⟩
        · rintro ⟨t, h1, h2, h3, h4⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
          · exact absurd h3 hbit
          · exact ⟨t, by omega, by omega, h3, h4⟩

/-- Membership in the read-back list is a set bit on a represented index
above `0`. -/
theorem mem_bitsToList {state bound n : Nat} (hw : 1 ≤ indexWidth bound) :
    n ∈ bitsToList state bound ↔
      ∃ t, 1 ≤ t ∧ t < indexWidth bound ∧ state.testBit t = true ∧
        numOfIndex t = n := by
  unfold bitsToList
  rw [mem_bitsToListGo]
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, by omega, h3, h4⟩
  · rintro ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, by omega, h3, h4⟩

theorem bitsToListGo_pairwise {state : Nat} :
    ∀ (fuel t0 : Nat), (bitsToListGo state t0 fuel).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t0
      exact List.Pairwise.nil
  | succ fuel ih =>
      intro t0
      unfold bitsToListGo
      by_cases hbit : state.testBit t0 = true
      · rw [if_pos hbit]
        rw [List.pairwise_cons]
        refine ⟨?_, ih (t0 + 1)⟩
        intro x hx
        obtain ⟨t, h1, _, _, rfl⟩ := (mem_bitsToListGo fuel (t0 + 1) x).mp hx
        exact numOfIndex_lt_numOfIndex.mpr (by omega)
      · rw [if_neg hbit]
        exact ih (t0 + 1)

/-- The read-back list is strictly ascending. -/
theorem bitsToList_pairwise_lt (state bound : Nat) :
    (bitsToList state bound).Pairwise (· < ·) :=
  bitsToListGo_pairwise _ _

/-- A prime of at least `5` is coprime to `6`: the residue fact that puts
primes onto sieve indices. -/
theorem prime_mod_six {n : Nat} (hp : Nat.Prime n) (h5 : 5 ≤ n) :
    n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : n % 2 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3 : n % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  omega

/-- All primes strictly below the bound, in ascending order. The compiled
sieve generates the initial segment at runtime, independently of the table. -/
def primesBelow (bound : Nat) : List Nat :=
  if bound ≤ 2 then []
  else if bound ≤ 3 then [2]
  else 2 :: 3 :: bitsToList (sieve bound (bound.sqrt + 1)) bound

/-- Exact membership in the runtime prime enumeration. -/
theorem mem_primesBelow {bound n : Nat} :
    n ∈ primesBelow bound ↔ n < bound ∧ Nat.Prime n := by
  have htwo : Nat.Prime 2 := by decide
  have hthree : Nat.Prime 3 := by decide
  unfold primesBelow
  split
  · rename_i hb
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hn hp
    have := hp.two_le
    omega
  · rename_i hb
    split
    · rename_i hb3
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl
        exact ⟨by omega, htwo⟩
      · rintro ⟨hn, hp⟩
        have := hp.two_le
        omega
    · rename_i hb3
      have hw : 1 ≤ indexWidth bound := by
        unfold indexWidth
        split <;> omega
      have hs : bound ≤ (bound.sqrt + 1) * (bound.sqrt + 1) :=
        Nat.le_of_lt (Nat.lt_succ_sqrt bound)
      simp only [List.mem_cons, mem_bitsToList hw]
      constructor
      · rintro (rfl | rfl | ⟨t, ht, hr, hbit, rfl⟩)
        · exact ⟨by omega, htwo⟩
        · exact ⟨by omega, hthree⟩
        · have hlt := numOfIndex_lt_iff.mpr hr
          exact ⟨hlt, (sieve_prime_iff hs (by omega) hlt).mp hbit⟩
      · rintro ⟨hn, hp⟩
        by_cases h2 : n = 2
        · exact Or.inl h2
        by_cases h3 : n = 3
        · exact Or.inr (Or.inl h3)
        have h5 : 5 ≤ n := by
          have := hp.two_le
          have h4 : n ≠ 4 := by
            intro h
            subst n
            exact (by decide : ¬ Nat.Prime 4) hp
          omega
        have heq := numOfIndex_indexOfNum (prime_mod_six hp h5)
        have ht : 0 < indexOfNum n := by unfold indexOfNum; omega
        have hlt : numOfIndex (indexOfNum n) < bound := by omega
        exact Or.inr (Or.inr ⟨indexOfNum n, ht,
          numOfIndex_lt_iff.mp hlt,
          (sieve_prime_iff hs ht hlt).mpr (by simpa only [heq] using hp), heq⟩)

/-- The runtime prime enumeration is strictly ascending. -/
theorem primesBelow_pairwise_lt (bound : Nat) :
    (primesBelow bound).Pairwise (· < ·) := by
  unfold primesBelow
  split
  · exact .nil
  · split
    · simp
    · rename_i hb hb3
      have hw : 1 ≤ indexWidth bound := by unfold indexWidth; split <;> omega
      have hlarge : ∀ n ∈ bitsToList (sieve bound (bound.sqrt + 1)) bound,
          3 < n := by
        intro n hn
        obtain ⟨t, ht, _, _, rfl⟩ := (mem_bitsToList hw).mp hn
        unfold numOfIndex
        omega
      simp only [List.pairwise_cons, List.mem_cons]
      refine ⟨?_, hlarge, bitsToList_pairwise_lt ..⟩
      intro n hn
      rcases hn with rfl | hn
      · decide
      · have := hlarge n hn
        omega

/-- No prime occurs twice in the runtime enumeration. -/
theorem primesBelow_nodup (bound : Nat) : (primesBelow bound).Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) (primesBelow_pairwise_lt bound)

end OMA.PrimeGapSieve

-- Source module BitInvariant
/-! Kernel certificate for the finite prime-gap score lower bound. The prime
test, counting invariant, and blocked scan are adapted from open-math-agents
PR 1002 (OeisA92243.conjecture1). Each transition additionally certifies a
lower bound for all earlier scores. Block equalities are checked by Lean. -/

open OeisA92243

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  low : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  let score := s.score + ((gap : ℤ) - s.gap).sign
  ⟨s.index + 1, p, gap, score, min s.low score⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧
  a s.index = s.score ∧ ∀ i ≤ s.index, s.low ≤ a i

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha, hlow⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index + 1) = b - s.last := by
    simp [OeisA92243.primeGap, hn, hl]
  have hscore : a (s.index + 1) = (next s b).score := by
    simp [next, score_succ hi, hgap, hg, ha]
  refine ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, hscore, ?_⟩
  intro i hit
  change i ≤ s.index + 1 at hit
  by_cases hprev : i ≤ s.index
  · exact (min_le_left _ _).trans (hlow i hprev)
  · have heq : i = s.index + 1 := by omega
    rw [heq, hscore]
    exact min_le_right _ _

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


lemma initial : Valid 6 ⟨2,5,2,1,0⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2, ?_⟩
  · simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  · intro i hi
    change i ≤ 2 at hi
    change (0 : ℤ) ≤ a i
    interval_cases i <;> norm_num [OeisA92243.a_0, OeisA92243.a_1, OeisA92243.a_2]


lemma initial_seven : Valid (numOfIndex 2) ⟨2, 5, 2, 1, 0⟩ :=
  valid_skip initial (by decide)

lemma skip_interval {a b : ℕ} {s : State} (hs : Valid a s) (hle : a ≤ b)
    (miss : ∀ j, a ≤ j → j < b → ¬ j.Prime) : Valid b s := by
  induction b, hle using Nat.le_induction with
  | base => exact hs
  | succ b hab ih =>
    exact valid_skip (ih fun j hj h => miss j hj (by omega)) (miss b hab (by omega))

/-- Advance one position in the list of numbers coprime to six. The skipped
    integers cannot be prime, since every prime above three is represented. -/
lemma bit_step {bound sqrtBound t : ℕ} {s : State}
    (ht : 0 < t) (hb : numOfIndex t < bound) (hq : bound ≤ sqrtBound * sqrtBound)
    (hs : Valid (numOfIndex t) s) :
    Valid (numOfIndex (t+1))
      (if (sieve bound sqrtBound).testBit t then next s (numOfIndex t) else s) := by
  have bgt : numOfIndex t < numOfIndex (t+1) := numOfIndex_lt_numOfIndex.mpr (by omega)
  have miss : ∀ j, numOfIndex t + 1 ≤ j → j < numOfIndex (t+1) → ¬ j.Prime := by
    intro j lo hi hp
    have hj : 5 ≤ j := by unfold numOfIndex at lo; omega
    have hx := numOfIndex_indexOfNum (prime_mod_six hp hj)
    rw [← hx] at lo hi
    have left := numOfIndex_lt_numOfIndex.mp (Nat.lt_of_succ_le lo)
    have right := numOfIndex_lt_numOfIndex.mp hi
    omega
  apply skip_interval _ bgt miss
  split <;> rename_i h
  · exact valid_next hs ((sieve_prime_iff hq ht hb).mp h)
  · exact valid_skip hs (fun hp => h ((sieve_prime_iff hq ht hb).mpr hp))

end OMA.PrimeGapBits

-- Source module ScoreFloor
/-! Certifying an interval floor from exact endpoint scores and an upper bound
    on the number of intervening prime-gap comparisons. -/

namespace OMA.PrimeGapBits
open OeisA92243

theorem adjacent_score (i : ℕ) : a i - 1 ≤ a (i+1) ∧ a (i+1) ≤ a i + 1 := by
  by_cases hi : 2 ≤ i
  · rw [score_succ hi]
    generalize ((OeisA92243.primeGap (i+1) : ℤ) - OeisA92243.primeGap i) = z
    rcases lt_trichotomy z 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      omega
    · rw [h]; simp
    · rw [Int.sign_eq_one_of_pos h]
      omega
  · interval_cases i <;> norm_num [a_0, a_1, a_2]

theorem score_lipschitz {l r : ℕ} (hlr : l ≤ r) :
    a l - ((r:ℤ) - l) ≤ a r ∧ a r ≤ a l + ((r:ℤ) - l) := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    have step := adjacent_score k
    push_cast
    omega

/-- If a walk moves by at most one at each step, a dip below the floor
    must be far enough from both endpoints. -/
theorem floor_from_endpoints {l r n : ℕ} {floor : ℤ}
    (left : l ≤ n) (right : n ≤ r)
    (budget : 2*floor - 1 ≤ a l + a r - ((r:ℤ) - l)) :
    floor ≤ a n := by
  obtain ⟨hl,_⟩ := score_lipschitz left
  obtain ⟨_,hr⟩ := score_lipschitz right
  omega

end OMA.PrimeGapBits

-- Source module WheelScore
/-! Connect batch counts of up and down comparisons to the official score at
    each block endpoint. All indices into the prime sequence are zero-based. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve OeisA92243

def wheelCount (t : ℕ) := Nat.count Nat.Prime (numOfIndex t)
def wheelIndex (t : ℕ) := wheelCount t - 1
noncomputable def wheelScore (t : ℕ) := a (wheelIndex t)

theorem no_prime_between_marks {i j : ℕ} (hi : 0 < i)
    (gap : ∀ k, i < k → k < j → ¬ (numOfIndex k).Prime) :
    ∀ n, numOfIndex i < n → n < numOfIndex j → ¬ n.Prime := by
  intro n hlo hhi hp
  have hn : 5 ≤ n := by unfold numOfIndex at hlo; omega
  have e := numOfIndex_indexOfNum (prime_mod_six hp hn)
  rw [←e] at hlo hhi hp
  exact gap _ (numOfIndex_lt_numOfIndex.mp hlo) (numOfIndex_lt_numOfIndex.mp hhi) hp

theorem count_between_marks {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (gap : ∀ k, i < k → k < j → ¬ (numOfIndex k).Prime) :
    wheelCount j = wheelCount i + (if (numOfIndex i).Prime then 1 else 0) := by
  have inc := numOfIndex_lt_numOfIndex.mpr hij
  have eq : Nat.count Nat.Prime (numOfIndex j) = Nat.count Nat.Prime (numOfIndex i + 1) := by
    refine le_antisymm ?_ (Nat.count_monotone _ (by omega))
    by_contra! h
    obtain ⟨n, hn, hp⟩ := Nat.exists_of_count_lt_count h
    exact no_prime_between_marks hi gap n hn.1 hn.2 hp
  simpa only [wheelCount, Nat.count_succ] using eq

theorem wheelCount_succ {t : ℕ} (ht : 0 < t) :
    wheelCount (t+1) = wheelCount t + (if (numOfIndex t).Prime then 1 else 0) :=
  count_between_marks ht (by omega) (fun k h₁ h₂ => by omega)

theorem wheelIndex_succ {t : ℕ} (ht : 0 < t) :
    wheelIndex (t+1) = wheelIndex t + (if (numOfIndex t).Prime then 1 else 0) := by
  have hmin : 2 ≤ wheelCount t := by
    have base : Nat.count Nat.Prime 5 = 2 := by decide
    rw [wheelCount, ←base]
    apply Nat.count_monotone
    unfold numOfIndex
    omega
  simp only [wheelIndex, wheelCount_succ ht]
  split <;> omega

theorem score_jump_of_three_marked {i j t : ℕ} (hi : 0 < i) (hij : i < j) (hjt : j < t)
    (pi : (numOfIndex i).Prime) (pj : (numOfIndex j).Prime) (pt : (numOfIndex t).Prime)
    (gij : ∀ k, i < k → k < j → ¬ (numOfIndex k).Prime)
    (gjt : ∀ k, j < k → k < t → ¬ (numOfIndex k).Prime) :
    wheelScore (t+1) - wheelScore t =
      (((numOfIndex t - numOfIndex j : ℕ) : ℤ) - (numOfIndex j - numOfIndex i : ℕ)).sign := by
  have hj : 0 < j := by omega
  have ht : 0 < t := by omega
  have c₁ := count_between_marks hi hij gij
  have c₂ := count_between_marks hj hjt gjt
  simp only [if_pos pi, if_pos pj] at c₁ c₂
  have low : 2 ≤ wheelCount i := by
    have base : Nat.count Nat.Prime 5 = 2 := by decide
    rw [wheelCount, ←base]
    apply Nat.count_monotone
    unfold numOfIndex
    omega
  have ix : wheelIndex t = wheelCount j := by unfold wheelIndex; omega
  have prv : wheelCount j - 1 = wheelCount i := by omega
  have nx : wheelIndex (t+1) = wheelCount j + 1 := by simp [wheelIndex_succ ht, pt, ix]
  have ni : Nat.nth Nat.Prime (wheelCount i) = numOfIndex i := Nat.nth_count pi
  have nj : Nat.nth Nat.Prime (wheelCount j) = numOfIndex j := Nat.nth_count pj
  have nt : Nat.nth Nat.Prime (wheelCount j+1) = numOfIndex t := c₂ ▸ Nat.nth_count pt
  rw [wheelScore, wheelScore, nx, ix, score_succ (by omega : 2 ≤ wheelCount j)]
  simp only [OeisA92243.primeGap, Nat.add_sub_cancel, prv, ni, nj, nt]
  omega

theorem score_jump_of_unmarked {t : ℕ} (ht : 0 < t) (h : ¬ (numOfIndex t).Prime) :
    wheelScore (t+1) - wheelScore t = 0 := by simp [wheelScore, wheelIndex_succ ht, h]

def onesBelow (mask width : ℕ) := Nat.count (fun j => mask.testBit j = true) width

theorem counted_wheel_index {t w mask : ℕ} (ht : 0 < t)
    (hp : ∀ j < w, mask.testBit j = true ↔ (numOfIndex (t+j)).Prime) :
    wheelIndex (t+w) = wheelIndex t + onesBelow mask w := by
  induction w with
  | zero => simp [onesBelow]
  | succ w ih =>
    have prev := ih (fun j hj => hp j (by omega))
    rw [show t+(w+1)=t+w+1 by omega, wheelIndex_succ (by omega : 0 < t+w), prev]
    simp only [onesBelow, Nat.count_succ, ←hp w (by omega), Nat.add_assoc]

/-- Pointwise rise/fall predicates determine the exact score change. -/
theorem counted_wheel_score {t w up down : ℕ}
    (steps : ∀ j < w, wheelScore (t+j+1) - wheelScore (t+j) =
      (if up.testBit j then 1 else 0) - (if down.testBit j then 1 else 0)) :
    wheelScore (t+w) = wheelScore t + (onesBelow up w : ℤ) - (onesBelow down w : ℤ) := by
  induction w with
  | zero => simp [onesBelow]
  | succ w ih =>
    have prev := ih (fun j hj => steps j (by omega))
    have now := steps w (by omega)
    rw [show t+(w+1)=t+w+1 by omega]
    simp only [onesBelow, Nat.count_succ, Nat.cast_add] at prev ⊢
    cases hu : up.testBit w <;> cases hd : down.testBit w <;>
      simp [hu, hd] at now ⊢ <;> omega

/-- Two certified checkpoints cover their entire interval in the prime sequence. -/
theorem endpoint_coverage {t w n : ℕ} {floor : ℤ}
    (hprev : ∀ i ≤ wheelIndex t, floor ≤ a i)
    (hbudget : 2*floor-1 ≤ wheelScore t + wheelScore (t+w) -
      ((wheelIndex (t+w) : ℤ) - wheelIndex t))
    (hn : n ≤ wheelIndex (t+w)) : floor ≤ a n := by
  by_cases already : n ≤ wheelIndex t
  · exact hprev n already
  · apply floor_from_endpoints (by omega : wheelIndex t ≤ n) hn
    exact hbudget

end OMA.PrimeGapBits

-- Source module Popcount
namespace ParallelScore

/-- A nibble at index b holds the number of set bits of the byte b. -/
def popByte (b : Nat) : Nat := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(b%256))) % 16

def countBits (width x : Nat) : Nat :=
  ∑ j ∈ Finset.range width, (x.testBit j).toNat

/-- Each of the 256 entries is checked by Lean's kernel against the eight test bits. -/
private theorem byte_certificate : ∀ b : Fin 256, popByte b.val = countBits 8 b.val := by
  decide +kernel

theorem popByte_eq (x : Nat) : popByte x = countBits 8 x := by
  let b : Fin 256 := ⟨x % 256,Nat.mod_lt _ (by decide)⟩
  have h := byte_certificate b
  change popByte (x%256)=countBits 8 (x%256) at h
  have eq : popByte (x%256)=popByte x := by simp [popByte]
  rw [eq] at h
  rw [h]
  unfold countBits
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,decide_eq_true (Finset.mem_range.mp hi),Bool.true_and]

/-- Split into equal halves, using the certified byte lookup at the leaves. -/
def popTree : Nat → Nat → Nat
  | 0, x => popByte x
  | k+1,x =>
    let width := 8*2^k
    popTree k (x % 2^width) + popTree k (x >>> width)

theorem popTree_eq (k x : Nat) : popTree k x = countBits (8*2^k) x := by
  induction k generalizing x with
  | zero => simpa only [popTree,pow_zero,Nat.mul_one] using popByte_eq x
  | succ k ih =>
    let n:=8*2^k
    have hwidth : 8*2^(k+1)=n+n := by dsimp [n]; rw [pow_succ,Nat.mul_comm _ 2,Nat.mul_left_comm,Nat.two_mul]
    rw [popTree,ih,ih,hwidth]
    change countBits n (x % 2^n) + countBits n (x >>> n) = countBits (n+n) x
    unfold countBits
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.testBit_mod_two_pow,decide_eq_true (Finset.mem_range.mp hj),Bool.true_and]
    · simp only [Nat.testBit_shiftRight]

/-- Count the lowest 2^w bits, as used by the aligned score blocks. -/
def blockPop (w x : Nat) : Nat :=
  if w<3 then popByte (x % 2^(2^w)) else popTree (w-3) x

theorem blockPop_eq (w x : Nat) : blockPop w x = countBits (2^w) x := by
  unfold blockPop
  split_ifs with h
  · rw [popByte_eq]
    have hw : 2^w ≤ 8 := (Nat.pow_le_pow_right (by decide) (by omega : w≤3) : 2^w ≤ 2^3)
    unfold countBits
    rw [← Finset.sum_subset (s₁:=Finset.range (2^w)) (s₂:=Finset.range 8) (Finset.range_mono hw)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Nat.testBit_mod_two_pow,decide_eq_true (Finset.mem_range.mp hj),Bool.true_and]
    · intro j _ hj
      have hl : ¬j<2^w := fun h => hj (Finset.mem_range.mpr h)
      simp [Nat.testBit_mod_two_pow, hl]
  · rw [popTree_eq]
    congr 1
    have hpow := pow_add (2:Nat) 3 (w-3)
    rw [show 3+(w-3)=w by omega] at hpow
    exact hpow.symm

theorem countBits_eq_count (width x : Nat) :
    countBits width x = Nat.count (fun j => x.testBit j = true) width := by
  induction width with
  | zero => simp [countBits]
  | succ width ih =>
    change (∑ i ∈ Finset.range (width+1),(x.testBit i).toNat) = _
    rw [Finset.sum_range_succ,Nat.count_succ]
    change countBits width x + _ = _
    rw [ih]
    cases x.testBit width <;> simp

theorem blockPop_count (w x : Nat) :
    blockPop w x = Nat.count (fun j => x.testBit j = true) (2^w) :=
  (blockPop_eq w x).trans (countBits_eq_count (2^w) x)

end ParallelScore

-- Source module FloorCheck
/-! An exact score at each end of a long block usually certifies its floor.
    Subdivide only when it is possible for the walk to have dipped below it. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

structure Tape where
  primes : ℕ
  up : ℕ
  down : ℕ

def Tape.drop (m : Tape) (n : ℕ) : Tape :=
  ⟨m.primes >>> n, m.up >>> n, m.down >>> n⟩

structure TapeSpec (m : Tape) (t w : ℕ) : Prop where
  prime : ∀ j < w, m.primes.testBit j = true ↔ (numOfIndex (t+j)).Prime
  delta : ∀ j < w, wheelScore (t+j+1) - wheelScore (t+j) =
    (if m.up.testBit j then 1 else 0) - (if m.down.testBit j then 1 else 0)

theorem TapeSpec.take {m : Tape} {t n w : ℕ} (spec : TapeSpec m t w) (h : n ≤ w) :
    TapeSpec m t n :=
  ⟨fun j hj => spec.prime j (by omega), fun j hj => spec.delta j (by omega)⟩

theorem TapeSpec.drop {m : Tape} {t n s w : ℕ} (spec : TapeSpec m t w) (h : n+s ≤ w) :
    TapeSpec (m.drop n) (t+n) s := by
  constructor
  · intro j hj
    simpa only [Tape.drop, Nat.testBit_shiftRight, Nat.add_assoc] using
      spec.prime (n+j) (by omega)
  · intro j hj
    simpa only [Tape.drop, Nat.testBit_shiftRight, Nat.add_assoc] using
      spec.delta (n+j) (by omega)

def Tape.endScore (m : Tape) (k : ℕ) (start : ℤ) : ℤ :=
  start + (blockPop k m.up : ℤ) - (blockPop k m.down : ℤ)

def Tape.budgetOK (m : Tape) (k : ℕ) (start floor : ℤ) : Bool :=
  decide (2*floor-1 ≤ start + m.endScore k start - (blockPop k m.primes : ℤ))

def checkFloor (floor : ℤ) : ℕ → Tape → ℤ → Bool
  | 0, m, start => m.budgetOK 0 start floor
  | k+1, m, start => m.budgetOK (k+1) start floor ||
      (checkFloor floor k m start &&
        checkFloor floor k (m.drop (2^k)) (m.endScore k start))

theorem TapeSpec.endpoint {m : Tape} {t k : ℕ} (spec : TapeSpec m t (2^k)) (ht : 0 < t) :
    wheelIndex (t+2^k) = wheelIndex t + blockPop k m.primes ∧
    wheelScore (t+2^k) = m.endScore k (wheelScore t) := by
  simp only [Tape.endScore, blockPop_count]
  exact ⟨counted_wheel_index ht spec.prime, counted_wheel_score spec.delta⟩

def Covered (floor : ℤ) (t : ℕ) : Prop := ∀ n ≤ wheelIndex t, floor ≤ OeisA92243.a n

theorem cover_with_budget {m : Tape} {t k : ℕ} {floor : ℤ} (ht : 0 < t)
    (spec : TapeSpec m t (2^k)) (prev : Covered floor t)
    (accept : m.budgetOK k (wheelScore t) floor = true) : Covered floor (t+2^k) := by
  obtain ⟨hp,hs⟩ := spec.endpoint ht
  simp only [Tape.budgetOK, decide_eq_true_eq] at accept
  intro n hn
  apply endpoint_coverage prev _ hn
  rw [hp, hs, Nat.cast_add]
  linarith

theorem checkFloor_sound {k t : ℕ} {m : Tape} {floor : ℤ}
    (ht : 0 < t) (spec : TapeSpec m t (2^k)) (prev : Covered floor t)
    (ok : checkFloor floor k m (wheelScore t) = true) : Covered floor (t+2^k) := by
  induction k generalizing t m with
  | zero => exact cover_with_budget ht spec prev ok
  | succ k ih =>
    simp only [checkFloor, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with block | halves
    · exact cover_with_budget ht spec prev block
    · obtain ⟨l,r⟩ := halves
      have width : (2:ℕ)^(k+1) = 2^k+2^k := by rw [pow_succ]; omega
      have left := spec.take (show 2^k ≤ 2^(k+1) by rw [width]; exact Nat.le_add_right ..)
      have right := spec.drop (n:=2^k) (s:=2^k) width.ge
      have c := ih ht left prev l
      rw [← (left.endpoint ht).2] at r
      have d := ih (ht.trans_le (Nat.le_add_right t (2^k))) right c r
      rwa [show t+2^k+2^k=t+2^(k+1) by omega] at d

end OMA.PrimeGapBits

-- Source module BitScan
namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve

/-- Advance on consecutive bits of one small word, with checked boundary states. -/
def scanWord (word : Nat) : Nat → Nat → Nat → State → State
  | 0, _, _, s => s
  | k+1, bit, t, s =>
    if word.testBit bit then scanWord word k (bit+1) (t+1) (next s (numOfIndex t))
    else scanWord word k (bit+1) (t+1) s

/-- Shift off one word after it has been scored. -/
def scanWords : Nat → Nat → Nat → State → State
  | 0, _, _, s => s
  | k+1, mask, t, s =>
    scanWords k (mask >>> 64) (t+64) (scanWord (mask % 2^64) 64 0 t s)

def verifyRows (full words : Nat) : Nat → State → List State → Bool
  | _, _, [] => true
  | t, s, e::es =>
    decide (scanWords words ((full >>> t) % 2^(64*words)) t s = e) &&
      verifyRows full words (t+64*words) e es

end OMA.PrimeGapBits

-- Source module BitScanCorrect
namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve

/-- A word cut out of the sieve advances the score invariant whenever its
    bits agree with the corresponding slice of the sieve. -/
theorem scanWord_valid {bound sqrtBound word t bit fuel : ℕ} {s : State}
    (hq : bound ≤ sqrtBound * sqrtBound) (ht : 0 < t)
    (hvalid : Valid (numOfIndex t) s)
    (hr : ∀ j, j < fuel → numOfIndex (t+j) < bound)
    (hb : ∀ j, j < fuel →
      word.testBit (bit+j) = (sieve bound sqrtBound).testBit (t+j)) :
    Valid (numOfIndex (t+fuel)) (scanWord word fuel bit t s) := by
  induction fuel generalizing bit t s with
  | zero => simpa [scanWord] using hvalid
  | succ fuel ih =>
    have here := bit_step ht (by simpa using hr 0 (Nat.zero_lt_succ _)) hq hvalid
    have current := hb 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at current
    rw [←current] at here
    have range' (j : ℕ) (hj : j < fuel) :
        numOfIndex (t+1+j) < bound := by
      simpa only [Nat.add_right_comm t 1 j, Nat.add_assoc] using
        hr (j+1) (by omega)
    have bits' (j : ℕ) (hj : j < fuel) :
        word.testBit (bit+1+j) = (sieve bound sqrtBound).testBit (t+1+j) := by
      simpa only [Nat.add_right_comm bit 1 j, Nat.add_right_comm t 1 j, Nat.add_assoc] using
        hb (j+1) (by omega)
    rw [scanWord]
    split <;> rename_i h
    · rw [if_pos h] at here
      simpa only [Nat.add_right_comm t 1 fuel, Nat.add_assoc] using
        ih (bit:=bit+1) (t:=t+1) (by omega) here range' bits'
    · rw [if_neg h] at here
      simpa only [Nat.add_right_comm t 1 fuel, Nat.add_assoc] using
        ih (bit:=bit+1) (t:=t+1) (by omega) here range' bits'

theorem scanWords_valid {bound sqrtBound mask t words : ℕ} {s : State}
    (hq : bound ≤ sqrtBound * sqrtBound) (ht : 0 < t)
    (hvalid : Valid (numOfIndex t) s)
    (hr : ∀ j, j < 64*words → numOfIndex (t+j) < bound)
    (hb : ∀ j, j < 64*words →
      mask.testBit j = (sieve bound sqrtBound).testBit (t+j)) :
    Valid (numOfIndex (t+64*words)) (scanWords words mask t s) := by
  induction words generalizing mask t s with
  | zero => simpa [scanWords] using hvalid
  | succ words ih =>
    rw [Nat.mul_succ] at hr hb ⊢
    have first := scanWord_valid (word:=mask % 2^64) (fuel:=64) (bit:=0) hq ht hvalid
      (fun j hj => hr j (by omega))
      (fun j hj => by simpa only [Nat.zero_add, Nat.testBit_mod_two_pow, decide_eq_true hj,
        Bool.true_and] using hb j (by omega))
    rw [scanWords]
    have rest := ih (t:=t+64) (mask:=mask >>> 64) (by omega) first
      (fun j hj => by simpa only [Nat.add_assoc] using hr (64+j) (by omega))
      (fun j hj => by simpa only [Nat.testBit_shiftRight, Nat.add_assoc] using hb (64+j) (by omega))
    rwa [show t+64+64*words = t+(64*words+64) by omega] at rest

end OMA.PrimeGapBits

-- Source module Checkpoints
/-! Numeric and logical interfaces for independently checked score blocks. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

structure Checkpoint where
  index : ℕ
  score : ℤ
  deriving DecidableEq

structure CheckpointAt (t : ℕ) (s : Checkpoint) : Prop where
  index : wheelIndex t = s.index
  score : wheelScore t = s.score
  floor : Covered (-303) t

def tapeStep (m : Tape) (k : ℕ) (s : Checkpoint) : Checkpoint :=
  ⟨s.index + blockPop k m.primes, m.endScore k s.score⟩

theorem checkpoint_step {m : Tape} {k t : ℕ} {s e : Checkpoint}
    (ht : 0 < t) (prev : CheckpointAt t s) (spec : TapeSpec m t (2^k))
    (step : tapeStep m k s = e) (floor : checkFloor (-303) k m s.score = true) :
    CheckpointAt (t+2^k) e := by
  subst e
  have ⟨idx,sc⟩ := spec.endpoint ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [tapeStep, prev.index] using idx
  · simpa only [tapeStep, prev.score] using sc
  · exact checkFloor_sound ht spec prev.floor (prev.score ▸ floor)

theorem complete_floor {t : ℕ} {s : Checkpoint}
    (done : CheckpointAt t s) (henough : 1000000 ≤ s.index) :
    OMA.R_OeisA92243_conjecture2_R1.H1 := by
  intro n hn
  exact done.floor n (done.index ▸ hn.trans henough)

end OMA.PrimeGapBits

-- Source module ParallelScore
namespace ParallelScore

structure Signs where
  up : Nat
  down : Nat
  seen : Nat

def signs (p oddMask : Nat) : Nat → Nat → Nat → Signs → Signs
  | 0, _, _, s => s
  | n+1, d, near, s =>
    let shifted := p <<< d
    let gap := (p &&& shifted) ^^^ ((p &&& shifted) &&& near)
    let short := gap &&& (near <<< d)
    let tie0 := gap &&& (p <<< (2*d))
    let tie := tie0 ^^^ (tie0 &&& short)
    let longer := gap ^^^ (short ||| tie)
    let rises := if d%2=1 then short ||| (tie &&& oddMask) else short
    let falls := if d%2=1 then longer ||| (tie ^^^ (tie &&& oddMask)) else longer
    signs p oddMask n (d+1) (near ||| shifted) ⟨s.up ||| rises, s.down ||| falls, s.seen ||| gap⟩

/-- Parallel bracket cancellation, all adjacent blocks of the same width at once. -/
def collapse (ones : Nat) : Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, _, u, d => (u,d)
  | k+1, half, u, d =>
    let unit := ones / (2^(2*half)-1)
    let low := unit * (2^half-1)
    let ul := u &&& low
    let ur := (u >>> half) &&& low
    let dl := d &&& low
    let dr := (d >>> half) &&& low
    let high := unit <<< (2*half-1)
    let bias := (high+ul)-dr
    let positive := ((bias &&& high) >>> (2*half-1)) * (2^(2*half)-1)
    let ud := (bias ^^^ (bias &&& high)) &&& positive
    let dd := (ud+dr)-ul
    collapse ones k (2*half) (ur+ud) (dl+dd)

def summary (mask widthLog halo maxGap : Nat) : Nat × Nat × Nat :=
  let width := 2^widthLog
  let initial := 2^(width+halo)-1
  let sg := signs mask ((initial/3)*2) maxGap 1 0 ⟨0,0,0⟩
  let result := collapse (2^width-1) widthLog 1 (sg.up >>> halo) (sg.down >>> halo)
  (result.1,result.2,(mask ^^^ sg.seen) >>> halo)

end ParallelScore

-- Source module SignProof
namespace ParallelScore

/-- No represented prime between the two marked wheel indices. -/
structure Adjacent (p a b : Nat) : Prop where
  lt : a < b
  left : p.testBit a = true
  right : p.testBit b = true
  empty : ∀ k, a < k → k < b → p.testBit k = false

/-- 'near' at stage d is the union of shifts by 1 through d−1. -/
def Near (p d n : Nat) : Prop := ∀ j,
  n.testBit j = true ↔ ∃ k, 0<k ∧ k<d ∧ k≤j ∧ p.testBit (j-k)=true

theorem near_zero (p : Nat) : Near p 1 0 := by
  intro j
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
  rintro ⟨k,h1,h2,_⟩
  omega

theorem near_next {p d n : Nat} (h : Near p d n) (hd : 0<d) :
    Near p (d+1) (n ||| (p <<< d)) := by
  intro j
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (prev | ⟨hj,hp⟩)
    · obtain ⟨k,hk,hkd,hkj,hp⟩ := (h j).mp prev
      exact ⟨k,hk,by omega,hkj,hp⟩
    · exact ⟨d,hd,by omega,hj,hp⟩
  · rintro ⟨k,hk,hkd,hkj,hp⟩
    by_cases he : k=d
    · subst k; exact Or.inr ⟨hkj,hp⟩
    · exact Or.inl ((h j).mpr ⟨k,hk,by omega,hkj,hp⟩)

theorem near_adjacent {p d n a b : Nat} (h : Near p d n) (adj : Adjacent p a b) :
    n.testBit b = decide (b-a<d) := by
  apply Bool.eq_iff_iff.mpr
  rw [h,decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hkd,hkb,hp⟩
    have empty := adj.empty (b-k)
    have ab := adj.lt
    by_cases hn : b-a<d
    · exact hn
    · rw [empty (by omega) (by omega)] at hp
      contradiction
  · intro hab
    have ab := adj.lt
    exact ⟨b-a,by omega,hab,by omega,by simpa only [show b-(b-a)=a by omega] using adj.left⟩

/-- x \\ y at the bit level, without signed complement. -/
def minusMask (x y : Nat) := x ^^^ (x &&& y)
theorem minus_bit (x y j : Nat) :
    (minusMask x y).testBit j = (x.testBit j && !(y.testBit j)) := by
  simp only [minusMask,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> rfl

def gapMask (p d n : Nat) := minusMask (p &&& (p <<< d)) n

theorem gap_adjacent {p d n a b : Nat} (hd : 0<d) (h : Near p d n) (adj : Adjacent p a b) :
    (gapMask p d n).testBit b = decide (b-a=d) := by
  simp only [gapMask,minus_bit,Nat.testBit_and,Nat.testBit_shiftLeft,adj.right,Bool.true_and,near_adjacent h adj]
  have ab := adj.lt
  by_cases de : b-a=d
  · have ge : d≤b := by omega
    have ba : b-d=a := by omega
    simp [de,ge,ba,adj.left]
  · by_cases lt : b-a<d
    · simp [lt,de]
    · have ge : d≤b := by omega
      have mid := adj.empty (b-d) (by omega) (by omega)
      simp [mid,de]

def smallMask (p d n : Nat) := gapMask p d n &&& (n <<< d)
def tieMask (p d n : Nat) := minusMask (gapMask p d n &&& (p <<< (2*d))) (smallMask p d n)
def longMask (p d n : Nat) := gapMask p d n ^^^ (smallMask p d n ||| tieMask p d n)
def ups (p odd d n : Nat) := if d%2=1 then smallMask p d n ||| (tieMask p d n &&& odd) else smallMask p d n
def downs (p odd d n : Nat) := if d%2=1 then longMask p d n ||| minusMask (tieMask p d n) odd else longMask p d n

theorem small_adjacent {p d n a b c : Nat} (hd : 0<d) (h : Near p d n)
    (ab : Adjacent p a b) (bc : Adjacent p b c) :
    (smallMask p d n).testBit c = decide (c-b=d ∧ b-a<d) := by
  simp only [smallMask,Nat.testBit_and,Nat.testBit_shiftLeft,gap_adjacent hd h bc]
  by_cases e : c-b=d
  · have t:=bc.lt; have ge : d≤c := by omega
    simp [e,ge,show c-d=b by omega,near_adjacent h ab]
  · simp [e]

theorem tie_adjacent {p d n a b c : Nat} (hd : 0<d) (h : Near p d n)
    (ab : Adjacent p a b) (bc : Adjacent p b c) :
    (tieMask p d n).testBit c = decide (c-b=d ∧ b-a=d) := by
  simp only [tieMask,minus_bit,Nat.testBit_and,Nat.testBit_shiftLeft,gap_adjacent hd h bc,small_adjacent hd h ab bc]
  have u := ab.lt; have v := bc.lt
  by_cases e : c-b=d
  · by_cases e' : b-a=d
    · simp [e,e',show c≥2*d by omega,show c-2*d=a by omega,ab.left]
    · by_cases lt : b-a<d
      · simp [e,e',lt]
      · have mid := ab.empty (c-2*d) (by omega) (by omega)
        simp [e,e',mid]
  · simp [e]

theorem long_adjacent {p d n a b c : Nat} (hd : 0<d) (h : Near p d n)
    (ab : Adjacent p a b) (bc : Adjacent p b c) :
    (longMask p d n).testBit c = decide (c-b=d ∧ d<b-a) := by
  simp only [longMask,Nat.testBit_xor,Nat.testBit_or,gap_adjacent hd h bc,small_adjacent hd h ab bc,tie_adjacent hd h ab bc]
  by_cases e : c-b=d <;> by_cases l : d<b-a <;> by_cases m : b-a=d <;> by_cases g : b-a<d <;>
    first | omega | simp [e,l,m,g]

def rising (prev cur : Nat) (odd : Bool) : Bool :=
  decide (prev<cur) || (decide (prev=cur) && decide (cur%2=1) && odd)

def falling (prev cur : Nat) (odd : Bool) : Bool :=
  decide (cur<prev) || (decide (prev=cur) && decide (cur%2=1) && !odd)

theorem ups_adjacent {p odd d n a b c : Nat} (hd : 0<d) (h : Near p d n)
    (ab : Adjacent p a b) (bc : Adjacent p b c) :
    (ups p odd d n).testBit c = (decide (c-b=d) && rising (b-a) (c-b) (odd.testBit c)) := by
  by_cases e : c-b=d <;> by_cases o : d%2=1 <;>
    simp [ups,rising,e,o,Nat.testBit_or,Nat.testBit_and,small_adjacent hd h ab bc,tie_adjacent hd h ab bc]

theorem downs_adjacent {p odd d n a b c : Nat} (hd : 0<d) (h : Near p d n)
    (ab : Adjacent p a b) (bc : Adjacent p b c) :
    (downs p odd d n).testBit c = (decide (c-b=d) && falling (b-a) (c-b) (odd.testBit c)) := by
  by_cases e : c-b=d <;> by_cases o : d%2=1 <;>
    simp [downs,falling,e,o,Nat.testBit_or,minus_bit,long_adjacent hd h ab bc,tie_adjacent hd h ab bc]

private theorem extend_window (old v : Bool) (d g k : Nat) :
    ((old || (decide (g=d) && v)) || (decide (d+1≤g ∧ g<d+1+k) && v)) =
    (old || (decide (d≤g ∧ g<d+(k+1)) && v)) := by
  have i : (g=d ∨ d+1≤g ∧ g<d+1+k) ↔ (d≤g ∧ g<d+(k+1)) := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  grind

def accumulate (p odd d n : Nat) (s : Signs) : Signs :=
  ⟨s.up ||| ups p odd d n, s.down ||| downs p odd d n, s.seen ||| gapMask p d n⟩

theorem signs_at {p odd a b c : Nat} (ab : Adjacent p a b) (bc : Adjacent p b c)
    (k d n : Nat) (hd : 0<d) (h : Near p d n) (s : Signs) :
    let result := signs p odd k d n s
    let hit := decide (d≤c-b ∧ c-b<d+k)
    let u := rising (b-a) (c-b) (odd.testBit c)
    let v := falling (b-a) (c-b) (odd.testBit c)
    result.up.testBit c = (s.up.testBit c || (hit && u)) ∧
    result.down.testBit c = (s.down.testBit c || (hit && v)) ∧
    result.seen.testBit c = (s.seen.testBit c || hit) := by
  induction k generalizing d n s with
  | zero =>
    simp only [signs,Nat.add_zero]
    have empty : ¬(d≤c-b ∧ c-b<d) := by omega
    simp [empty]
  | succ k ih =>
    let s' := accumulate p odd d n s
    have r := ih (d+1) (n ||| (p <<< d)) (by omega) (near_next h hd) s'
    change _ ∧ _ ∧ _ at r ⊢
    obtain ⟨ru,rd,rs⟩ := r
    refine ⟨ru.trans ?_,rd.trans ?_,rs.trans ?_⟩
    · simp only [s',accumulate,Nat.testBit_or,ups_adjacent hd h ab bc]
      exact extend_window _ _ _ _ _
    · simp only [s',accumulate,Nat.testBit_or,downs_adjacent hd h ab bc]
      exact extend_window _ _ _ _ _
    · simp only [s',accumulate,Nat.testBit_or,gap_adjacent hd h bc]
      simpa only [Bool.and_true] using extend_window (s.seen.testBit c) true d (c-b) k

theorem full_signs {p odd a b c : Nat} (ab : Adjacent p a b) (bc : Adjacent p b c) (D : Nat) :
    let result := signs p odd D 1 0 ⟨0,0,0⟩
    result.up.testBit c = (decide (c-b≤D) && rising (b-a) (c-b) (odd.testBit c)) ∧
    result.down.testBit c = (decide (c-b≤D) && falling (b-a) (c-b) (odd.testBit c)) ∧
    result.seen.testBit c = decide (c-b≤D) := by
  have hbb := bc.lt
  have he : (1≤c-b ∧ c-b<1+D) ↔ c-b≤D := by omega
  simpa only [he,Nat.zero_testBit,Bool.false_or] using
    signs_at (odd:=odd) ab bc D 1 0 (by decide) (near_zero p) ⟨0,0,0⟩

def wheel (t : Nat) := 3*t+1+t%2

theorem rising_wheel {a b c : Nat} (ab : a<b) (bc : b<c) (base : Nat) :
    rising (b-a) (c-b) (decide ((base+c)%2=1)) =
    decide (wheel (base+b)-wheel (base+a) < wheel (base+c)-wheel (base+b)) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply decide_eq_true
    simp only [rising,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    dsimp only [wheel]
    omega
  · intro h
    have hh := of_decide_eq_true h
    dsimp only [wheel] at hh
    simp only [rising,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega

theorem falling_wheel {a b c : Nat} (ab : a<b) (bc : b<c) (base : Nat) :
    falling (b-a) (c-b) (decide ((base+c)%2=1)) =
    decide (wheel (base+c)-wheel (base+b) < wheel (base+b)-wheel (base+a)) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply decide_eq_true
    simp only [falling,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at h
    dsimp only [wheel]
    omega
  · intro h
    have hh := of_decide_eq_true h
    dsimp only [wheel] at hh
    simp only [falling,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

theorem no_phantom {p c : Nat} (off : p.testBit c=false) (odd k d n : Nat) (s : Signs) :
    let r := signs p odd k d n s
    r.up.testBit c=s.up.testBit c ∧ r.down.testBit c=s.down.testBit c ∧ r.seen.testBit c=s.seen.testBit c := by
  induction k generalizing d n s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    let s' := accumulate p odd d n s
    have r := ih (d+1) (n ||| (p <<< d)) s'
    change _ ∧ _ ∧ _ at r ⊢
    obtain ⟨hu,hd,hs⟩ := r
    refine ⟨hu.trans ?_,hd.trans ?_,hs.trans ?_⟩ <;>
      by_cases b : d%2=1 <;>
      simp [s',accumulate,ups,downs,longMask,tieMask,smallMask,gapMask,minus_bit,b,
        Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,off]

theorem full_off {p c : Nat} (off : p.testBit c=false) (odd D : Nat) :
    let r := signs p odd D 1 0 ⟨0,0,0⟩
    r.up.testBit c=false ∧ r.down.testBit c=false ∧ r.seen.testBit c=false := by
  simpa only [Nat.zero_testBit] using no_phantom off odd D 1 0 ⟨0,0,0⟩

/-- Direct bridge to numerical prime gaps under a certified coverage bit. -/
theorem scores_of_seen {p odd a b c : Nat} (ab : Adjacent p a b) (bc : Adjacent p b c)
    (D base : Nat) (parity : odd.testBit c=decide ((base+c)%2=1))
    (seen : (signs p odd D 1 0 ⟨0,0,0⟩).seen.testBit c=true) :
    let result := signs p odd D 1 0 ⟨0,0,0⟩
    let x := wheel (base+b) - wheel (base+a)
    let y := wheel (base+c) - wheel (base+b)
    result.up.testBit c=decide (x<y) ∧ result.down.testBit c=decide (y<x) := by
  obtain ⟨hu,hd,hs⟩ := full_signs (odd:=odd) ab bc D
  have sh : decide (c-b≤D)=true := hs.symm.trans seen
  exact ⟨by simpa only [sh,Bool.true_and,parity,rising_wheel ab.lt bc.lt] using hu,
         by simpa only [sh,Bool.true_and,parity,falling_wheel ab.lt bc.lt] using hd⟩

end ParallelScore

-- Source module TapeProof
/-! Certified sign tape from two earlier marked wheel positions. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

/-- Choose the largest marked predecessor; an older marked anchor stays below it. -/
theorem last_mark {p anchor c : ℕ} (hlt : anchor<c) (ha : p.testBit anchor=true)
    (hc : p.testBit c=true) : ∃ b, anchor≤b ∧ Adjacent p b c := by
  let f := (Finset.range c).filter fun i => p.testBit i
  have mem : anchor ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,ha⟩
  have ne : f.Nonempty := ⟨anchor,mem⟩
  let b := f.max' ne
  have bm := Finset.mem_filter.mp (f.max'_mem ne)
  refine ⟨b,Finset.le_max' f _ mem,⟨Finset.mem_range.mp bm.1,bm.2,hc,?_⟩⟩
  intro j hj hltj
  apply Bool.eq_false_iff.mpr
  intro hjt
  have hle := Finset.le_max' f j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltj,hjt⟩)
  exact (Nat.not_le_of_lt hj) hle

def signTape (p odd halo D : ℕ) : Tape :=
  let s := signs p odd D 1 0 ⟨0,0,0⟩
  ⟨p >>> halo,s.up >>> halo,s.down >>> halo⟩

theorem signTape_spec {p odd base halo width D : ℕ}
    (hbase : 0<base)
    (prime : ∀ i < halo+width, p.testBit i=true ↔ (numOfIndex (base+i)).Prime)
    (anchors : ∃ u v, u<v ∧ v<halo ∧ p.testBit u=true ∧ p.testBit v=true)
    (parity : ∀ i < halo+width, odd.testBit i=decide ((base+i)%2=1))
    (coverage : ∀ i, halo ≤ i → i < halo+width → p.testBit i = true →
      (signs p odd D 1 0 ⟨0,0,0⟩).seen.testBit i=true) :
    TapeSpec (signTape p odd halo D) (base+halo) width := by
  constructor
  · intro j hj
    simpa only [signTape,Nat.testBit_shiftRight,Nat.add_assoc] using prime (halo+j) (by omega)
  · intro j hj
    let c := halo+j
    have hc : c<halo+width := by omega
    have eq : base+halo+j = base+c := by omega
    simp only [signTape,Nat.testBit_shiftRight,eq]
    by_cases hm : p.testBit c=true
    · obtain ⟨u,v,uv,vh,pu,pv⟩ := anchors
      obtain ⟨b,vb,bc⟩ := last_mark (show v<c by omega) pv hm
      obtain ⟨a,ua,ab⟩ := last_mark (show u<b by omega) pu bc.left
      have lt1 := ab.lt
      have lt2 := bc.lt
      have pi := (prime a (by omega)).mp ab.left
      have pj := (prime b (by omega)).mp bc.left
      have pt := (prime c hc).mp hm
      have nogap {x y : ℕ} (ay : Adjacent p x y) (hy : y<halo+width) :
          ∀ k, base+x<k → k<base+y → ¬(numOfIndex k).Prime := by
        intro k hl hr hk
        have hh := (prime (k-base) (by omega)).mpr (by simpa only [show base+(k-base)=k by omega] using hk)
        rw [ay.empty _ (by omega) (by omega)] at hh
        contradiction
      rw [score_jump_of_three_marked (i:=base+a) (j:=base+b) (by omega) (by omega) (by omega)
        pi pj pt (nogap ab (by omega)) (nogap bc hc)]
      obtain ⟨su,sd⟩ := scores_of_seen ab bc D base (parity c hc) (coverage c (by omega) hc hm)
      change (signs p odd D 1 0 ⟨0,0,0⟩).up.testBit (halo+j)=_ at su
      change (signs p odd D 1 0 ⟨0,0,0⟩).down.testBit (halo+j)=_ at sd
      rw [su,sd]
      change (((numOfIndex (base+c)-numOfIndex (base+b) : ℕ) : ℤ) - (numOfIndex (base+b)-numOfIndex (base+a) : ℕ)).sign =
        (if decide (numOfIndex (base+b)-numOfIndex (base+a)<numOfIndex (base+c)-numOfIndex (base+b)) then 1 else 0) -
        (if decide (numOfIndex (base+c)-numOfIndex (base+b)<numOfIndex (base+b)-numOfIndex (base+a)) then 1 else 0)
      simp only [decide_eq_true_eq]
      generalize numOfIndex (base+c)-numOfIndex (base+b) = gy
      generalize numOfIndex (base+b)-numOfIndex (base+a) = gx
      rcases lt_trichotomy gx gy with h | h | h
      · simp [h, h.not_gt, Int.sign_eq_one_of_pos (show 0 < (gy:ℤ)-gx by omega)]
      · subst gy; simp
      · simp [h, h.not_gt, Int.sign_eq_neg_one_of_neg (show (gy:ℤ)-gx < 0 by omega)]
    · have ho := full_off (Bool.eq_false_iff.mpr hm) odd D
      obtain ⟨h1,h2,_⟩ := ho
      rw [score_jump_of_unmarked (by omega) (fun h => hm ((prime c hc).mpr h))]
      change (0:ℤ) = (if (signs p odd D 1 0 ⟨0,0,0⟩).up.testBit c then 1 else 0) -
        (if (signs p odd D 1 0 ⟨0,0,0⟩).down.testBit c then 1 else 0)
      rw [h1,h2]; decide

/-- The cheap wheel parity mask is also a certified arithmetic-progression mask. -/
theorem tape_parity {base width i : ℕ} (even : base%2=0) (hi : i<width) :
    (markMask 1 2 width).testBit i = decide ((base+i)%2=1) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_markMask (by decide),decide_eq_true_eq]
  constructor
  · rintro ⟨_,k,hk⟩; omega
  · intro h
    exact ⟨hi,i/2,by omega⟩

end OMA.PrimeGapBits

-- Source module TapeCertificate
/-! Directly executable hypotheses for the 128 + 4096 wheel-index row. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

def odd4224 := ((2^4224-1)/3)*2

private theorem odd4224_spec : odd4224 = markMask 1 2 4224 := by decide +kernel

theorem anchors_from_pop {p k : ℕ} (h : 2≤blockPop k p) :
    ∃ u v, u<v ∧ v<2^k ∧ p.testBit u=true ∧ p.testBit v=true := by
  rw [blockPop_count,Nat.count_eq_card_filter_range] at h
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨ar,ap⟩ := Finset.mem_filter.mp ha
  obtain ⟨br,bp⟩ := Finset.mem_filter.mp hb
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,b,l,Finset.mem_range.mp br,ap,bp⟩
  · exact ⟨b,a,l,Finset.mem_range.mp ar,bp,ap⟩

theorem coverage_from_xor {p seen halo : ℕ} (eq : (p ^^^ seen) >>> halo = 0)
    (i : ℕ) (hi : halo ≤ i) (hp : p.testBit i=true) : seen.testBit i=true := by
  have hz := congrArg (fun n : ℕ => n.testBit (i-halo)) eq
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor,Nat.zero_testBit,
    show halo+(i-halo)=i by omega,hp] at hz
  cases h : seen.testBit i <;> simp_all

theorem signTape4096_spec {p base D : ℕ}
    (hbase : 0<base) (even : base%2=0)
    (prime : ∀ i < 4224, p.testBit i=true ↔ (numOfIndex (base+i)).Prime)
    (halo : 2≤blockPop 7 p)
    (coverage : (p ^^^ (signs p odd4224 D 1 0 ⟨0,0,0⟩).seen) >>> 128=0) :
    TapeSpec (signTape p odd4224 128 D) (base+128) 4096 := by
  apply signTape_spec hbase prime (anchors_from_pop halo)
  · intro i hi; rw [odd4224_spec]
    exact tape_parity even hi
  · exact fun i h _ => coverage_from_xor coverage i h

end OMA.PrimeGapBits

-- Source module Segment
namespace OMA.PrimeGapSieve

/-- First progression index measured relative to the start of this block. -/
def localStart (base first step : ℕ) : ℕ :=
  first + step * ((base-first+step-1)/step) - base

theorem progression_shift {base first step j : ℕ} (hs : 0<step) :
    (∃ k, j=localStart base first step + step*k) ↔
    ∃ k, base+j=first+step*k := by
  let z := (base-first) ⌈/⌉ step
  have hz : base-first ≤ step*z := le_smul_ceilDiv hs
  have hfit : base ≤ first+step*z := by omega
  have ls : localStart base first step = first+step*z-base := by
    simp [localStart,z,Nat.ceilDiv_eq_add_pred_div]
  have ee : base+localStart base first step = first+step*z := by rw [ls]; omega
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨z+k,by rw [hk,←Nat.add_assoc,ee,Nat.mul_add]; omega⟩
  · rintro ⟨k,hk⟩
    have zk : z ≤ k := (ceilDiv_le_iff_le_smul hs).mpr (show base-first ≤ step*k by omega)
    refine ⟨k-z,?_⟩
    have hh : step*k = step*z + step*(k-z) := by rw [←Nat.mul_add]; congr 1; omega
    omega

/-- The block mask avoids constructing a huge out-of-window seed and handles
strides exceeding the width with a single set bit. -/
def localMark (base first step width : ℕ) : ℕ :=
  let i := localStart base first step
  if i ≥ width then 0 else if step ≥ width then 2^i else markMask i step width

theorem localMark_bit {base first step width j : ℕ} (hs : 0<step) (hj : j < width) :
    (localMark base first step width).testBit j = true ↔ ∃ k, base+j=first+step*k := by
  rw [←progression_shift hs]
  unfold localMark
  dsimp only
  split_ifs with h h'
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists]
    intro k
    omega
  · simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro e; exact ⟨0,by omega⟩
    · rintro ⟨k,hk⟩
      by_cases h0 : k=0
      · simpa [h0,eq_comm] using hk
      · have hle : step ≤ step*k := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left step (show 1≤k by omega)
        omega
  · rw [testBit_markMask hs]
    exact and_iff_right hj

theorem localMark_agrees {base first step width big j : ℕ} (hs : 0<step)
    (hj : j<width) (hb : base+j<big) :
    (localMark base first step width).testBit j = (markMask first step big).testBit (base+j) := by
  apply Bool.eq_iff_iff.mpr
  rw [localMark_bit hs hj,testBit_markMask hs,and_iff_right hb]

def segmentClear (base width state s : ℕ) : ℕ :=
  let p := numOfIndex s
  state &&& ((2^width-1) ^^^
    (localMark base (indexOfNum (p*p)) (2*p) width |||
     localMark base (indexOfNum (p*numOfIndex (s+1))) (2*p) width))

def segmentGo (base width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, st => st
  | s, k+1, st => segmentGo base width (s+1) k (segmentClear base width st s)

theorem segmentGo_agrees (b w big k s st ST j : ℕ) (hj : j<w) (hu : b+j<big)
    (he : st.testBit j = ST.testBit (b+j)) :
    (segmentGo b w s k st).testBit j = (sieveGoRange big s k ST).testBit (b+j) := by
  induction k generalizing s st ST with
  | zero => exact he
  | succ k ih =>
    apply ih (s:=s+1)
    have hs : 0 < 2*numOfIndex s := by unfold numOfIndex; omega
    simp only [segmentClear,markCandidate,testBit_clear hj,testBit_clear hu,Nat.testBit_or,he,
      localMark_agrees hs hj hu]

def segmentMask (_bound sqrtBound base width : ℕ) : ℕ :=
  segmentGo base width 1 (indexWidth (sqrtBound+1)-1)
    (if base=0 then sieveInit width else 2^width-1)

theorem segmentMask_agrees {bound sqrtBound base width j : ℕ}
    (hj : j<width) (hu : base+j < indexWidth bound) :
    (segmentMask bound sqrtBound base width).testBit j = (sieve bound sqrtBound).testBit (base+j) := by
  apply segmentGo_agrees _ _ _ _ _ _ _ _ hj hu
  rw [testBit_sieveInit (by omega),decide_eq_true hu,Bool.and_true]
  split_ifs with hb
  · subst base
    simp [testBit_sieveInit (by omega : 1≤width),hj]
  · simp [Nat.testBit_two_pow_sub_one,hj,show 0<base+j by omega]

theorem segmentMask_prime_iff {bound sqrtBound base width j : ℕ} (hs : bound ≤ sqrtBound*sqrtBound)
    (hj : j<width) (hpos : 0<base+j) (hr : numOfIndex (base+j)<bound) :
    (segmentMask bound sqrtBound base width).testBit j = true ↔ (numOfIndex (base+j)).Prime := by
  rw [segmentMask_agrees hj (numOfIndex_lt_iff.mp hr)]
  exact sieve_prime_iff hs hpos hr

end OMA.PrimeGapSieve

-- Source module PrimeSegment
namespace OMA.PrimeGapSieve

def primeSegGo (base width state : Nat) : List Nat → Nat
  | [] => state
  | s :: ss => primeSegGo base width (segmentClear base width state s) ss

def primeSegMask (base width : Nat) (seeds : List Nat) : Nat :=
  primeSegGo base width (if base=0 then sieveInit width else 2^width-1) seeds

theorem clear_prime_bit {b w j s st : ℕ} (hj : j<w) :
    (segmentClear b w st s).testBit j = true ↔ st.testBit j = true ∧
      ¬ (numOfIndex s ∣ numOfIndex (b+j) ∧ numOfIndex s * numOfIndex s ≤ numOfIndex (b+j)) := by
  let big := b+j+1
  have hi : b+j<big := by dsimp [big]; omega
  have hs : 0<2*numOfIndex s := by unfold numOfIndex; omega
  rw [←mem_markPair_iff hi]
  unfold segmentClear
  rw [testBit_clear hj, Bool.and_eq_true, Bool.not_eq_true']
  simp only [Nat.testBit_or, localMark_agrees hs hj hi]
  cases (markMask _ _ big).testBit (b+j) <;> cases (markMask _ _ big).testBit (b+j) <;> simp

theorem primeSegGo_spec {b w j : Nat} (hj : j<w) (ss : List Nat) (st : Nat) :
    (primeSegGo b w st ss).testBit j = true ↔ st.testBit j = true ∧
      ∀ s ∈ ss, ¬ (numOfIndex s ∣ numOfIndex (b+j) ∧ numOfIndex s * numOfIndex s ≤ numOfIndex (b+j)) := by
  induction ss generalizing st with
  | nil => simp [primeSegGo]
  | cons s ss ih =>
    rw [primeSegGo,ih,clear_prime_bit hj,List.forall_mem_cons]
    tauto

theorem primeSegMask_spec {b w j bound sqrtBound : ℕ} (ss : List Nat)
    (hpos : ∀ s∈ss, 0<s)
    (hcover : ∀ s, 0<s → numOfIndex s ≤ sqrtBound → (numOfIndex s).Prime → s∈ss)
    (hsqrt : bound ≤ sqrtBound*sqrtBound) (hj : j<w) (hi : 0<b+j)
    (hr : numOfIndex (b+j) < bound) :
    (primeSegMask b w ss).testBit j = true ↔ (numOfIndex (b+j)).Prime := by
  unfold primeSegMask
  rw [primeSegGo_spec hj]
  have init : (if b=0 then sieveInit w else 2^w-1).testBit j = true := by
    split_ifs with e
    · subst b; simp_all [testBit_sieveInit (by omega : 1≤w)]
    · simp [Nat.testBit_two_pow_sub_one,hj]
  rw [and_iff_right init]
  let n := numOfIndex (b+j)
  have nge : 5≤n := by unfold n numOfIndex; omega
  constructor
  · intro h
    by_contra! hnp
    obtain ⟨q,hq,dv,sq⟩ := exists_prime_le_sqrt (n:=n) (by omega) hnp
    have res := mod6_of_dvd dv (numOfIndex_mod6 (b+j))
    have h5 : 5≤q := by have := hq.two_le; omega
    have back := numOfIndex_indexOfNum res
    have positive : 0 < indexOfNum q := by unfold indexOfNum; omega
    have small : q ≤ sqrtBound := by
      by_contra! H
      have le := Nat.mul_le_mul H.le H.le
      omega
    have inc := hcover (indexOfNum q) positive (by simpa only [back] using small)
      (by simpa only [back] using hq)
    exact h _ inc (by simpa only [back] using And.intro dv sq)
  · intro hn s hsm ⟨dv,sq⟩
    have := hpos s hsm
    have h5 : 5≤numOfIndex s := by unfold numOfIndex; omega
    rcases hn.eq_one_or_self_of_dvd _ dv with e|e
    · omega
    · rw [e] at sq
      change n*n≤n at sq
      nlinarith

end OMA.PrimeGapSieve

-- Source module SeedPrimes
namespace OMA.PrimeGapSieve

def primeSeedWord : Nat := 0x6ec1309c260b09a05493438854b426465b94481f210286198c6d5804781328d1c021902c5130c9806b0892a4834b0876243265cbd4e423218816c9040348b0a8b742da0635384e12c041276189e290994f4a06182a27d084891d055262701d025bb0ccb4488be45cbc2412a0058f6e0916b12a498152bc16659b14ac2b24c0f0f09e624334d4924b1ae475a96a5062cc8f2d9932d4b943c276a9bc479ad66c3f2ddaf6fe

lemma primeSeedWord_eq : primeSeedWord = sieve 3941 63 := by decide +kernel

set_option maxRecDepth 8192 in
def primeSeeds : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 42, 43, 45, 46, 49, 50, 52, 54, 55, 57, 59, 60, 63, 64, 65, 66, 70, 74, 75, 76, 77, 79, 80, 83, 85, 87, 89, 90, 92, 93, 94, 97, 102, 103, 104, 105, 110, 112, 115, 116, 117, 119, 122, 124, 126, 127, 129, 132, 133, 136, 139, 140, 143, 144, 146, 147, 149, 152, 153, 154, 155, 159, 162, 163, 166, 167, 169, 173, 174, 180, 182, 185, 187, 189, 190, 192, 195, 197, 199, 200, 202, 204, 205, 206, 210, 213, 214, 215, 217, 219, 220, 224, 225, 227, 230, 233, 236, 239, 242, 244, 246, 247, 250, 252, 253, 256, 257, 262, 265, 269, 270, 273, 274, 275, 276, 279, 284, 285, 286, 287, 292, 293, 294, 295, 302, 303, 306, 309, 312, 313, 315, 317, 322, 323, 325, 327, 330, 332, 336, 337, 339, 340, 343, 344, 346, 349, 350, 353, 354, 356, 362, 363, 364, 365, 367, 369, 372, 374, 376, 383, 384, 387, 390, 393, 395, 397, 400, 404, 405, 407, 409, 410, 412, 416, 419, 425, 426, 427, 429, 430, 432, 433, 434, 435, 439, 440, 442, 453, 455, 457, 460, 466, 469, 474, 475, 476, 477, 479, 482, 483, 484, 486, 490, 493, 494, 495, 496, 497, 499, 503, 507, 510, 514, 516, 517, 519, 522, 523, 526, 527, 532, 533, 535, 536, 537, 539, 540, 542, 545, 552, 554, 555, 556, 564, 565, 566, 569, 573, 574, 577, 580, 582, 584, 586, 592, 594, 595, 596, 600, 603, 607, 610, 615, 620, 622, 623, 624, 625, 626, 629, 633, 635, 637, 643, 644, 649, 650, 657, 659, 662, 664, 665, 666, 667, 670, 672, 675, 676, 679, 684, 687, 689, 693, 694, 695, 696, 699, 703, 704, 709, 710, 712, 713, 714, 717, 720, 726, 734, 735, 737, 740, 745, 746, 747, 750, 755, 756, 757, 760, 762, 764, 765, 769, 770, 777, 779, 780, 782, 783, 785, 790, 792, 793, 794, 796, 797, 799, 803, 805, 807, 812, 813, 815, 819, 822, 824, 825, 834, 840, 843, 846, 847, 849, 850, 852, 859, 863, 864, 869, 872, 873, 877, 882, 885, 886, 887, 890, 892, 894, 895, 896, 897, 899, 902, 903, 904, 906, 909, 910, 913, 916, 917, 922, 925, 929, 930, 932, 933, 934, 939, 944, 945, 947, 950, 952, 953, 959, 962, 965, 967, 969, 972, 975, 979, 984, 985, 987, 989, 990, 999, 1000, 1003, 1006, 1007, 1012, 1013, 1016, 1020, 1022, 1026, 1027, 1029, 1036, 1039, 1040, 1045, 1054, 1055, 1056, 1060, 1062, 1063, 1067, 1069, 1072, 1073, 1076, 1083, 1084, 1085, 1086, 1090, 1099, 1100, 1102, 1104, 1106, 1107, 1109, 1110, 1114, 1115, 1119, 1120, 1123, 1124, 1129, 1130, 1135, 1137, 1144, 1149, 1152, 1153, 1154, 1155, 1156, 1163, 1166, 1170, 1172, 1175, 1176, 1177, 1179, 1180, 1182, 1185, 1186, 1190, 1193, 1194, 1197, 1202, 1204, 1205, 1207, 1210, 1212, 1214, 1219, 1223, 1224, 1225, 1230, 1232, 1233, 1236, 1239, 1242, 1244, 1246, 1253, 1255, 1256, 1259, 1264, 1265, 1267, 1273, 1274, 1277, 1282, 1283, 1284, 1287, 1292, 1293, 1296, 1302, 1303, 1305, 1306, 1307, 1309, 1310]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem primeSeeds_eq : primeSeeds = ((List.range 1314).filter fun s => primeSeedWord.testBit s) := by
  apply eq_of_beq
  decide +kernel

theorem primeSeeds_positive (s : Nat) (hm : s∈primeSeeds) : 0<s := by
  rw [primeSeeds_eq,List.mem_filter] at hm
  by_contra! h
  have eq : s=0 := by omega
  exact (by decide : primeSeedWord.testBit 0 ≠true) (eq ▸ hm.2)

theorem primeSeeds_complete (s : Nat) (h : 0<s) (hmax : numOfIndex s ≤ 3940)
    (hp : (numOfIndex s).Prime) : s∈primeSeeds := by
  rw [primeSeeds_eq,List.mem_filter,primeSeedWord_eq]
  exact ⟨List.mem_range.mpr (by unfold numOfIndex at hmax; omega),
    (sieve_prime_iff (by decide : 3941 ≤ 63*63) h (by omega)).mpr hp⟩

theorem primeSeeds_mask_spec (b w j : Nat) (hj : j<w) (hp : 0<b+j) (hr : numOfIndex (b+j)<3940^2) :
    (primeSegMask b w primeSeeds).testBit j = true ↔ (numOfIndex (b+j)).Prime :=
  primeSegMask_spec primeSeeds primeSeeds_positive primeSeeds_complete (by decide) hj hp hr

end OMA.PrimeGapSieve

-- Source module PeriodSegment
namespace OMA.PrimeGapSieve

def shiftedPeriod (base first step width period : Nat) : Nat :=
  let start := localStart base first step
  if start < width then period <<< start else 0

lemma shiftedPeriod_agrees {base first step width j period : ℕ} (hs : 0<step) (hj : j<width)
    (hper : ∀ i, i<width → (period.testBit i = true ↔ ∃ k, i=step*k)) :
    (shiftedPeriod base first step width period).testBit j = (localMark base first step width).testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [localMark_bit hs hj, ←progression_shift hs]
  let t := localStart base first step
  unfold shiftedPeriod
  dsimp only
  split_ifs with ht
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq]
    change (t≤j ∧ period.testBit (j-t)=true) ↔ ∃ k,j=t+step*k
    rw [hper _ (by omega)]
    constructor
    · rintro ⟨h,k,hk⟩; exact ⟨k,by omega⟩
    · rintro ⟨k,hk⟩; exact ⟨by omega,k,by omega⟩
  · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff,not_exists]
    intro k
    omega

def periodClear (base width state s period : Nat) : Nat :=
  let p := numOfIndex s
  state &&& ((2^width-1) ^^^
    (shiftedPeriod base (indexOfNum (p*p)) (2*p) width period |||
     shiftedPeriod base (indexOfNum (p*numOfIndex (s+1))) (2*p) width period))

def periodGo (base width state : Nat) : List (Nat × Nat) → Nat
  | [] => state
  | (s,period) :: ss => periodGo base width (periodClear base width state s period) ss

def periodMask (base width : Nat) (ss : List (Nat × Nat)) : Nat :=
  periodGo base width (if base=0 then sieveInit width else 2^width-1) ss

theorem periodMask_agrees {b w j : Nat} (ss : List (Nat × Nat)) (hj : j<w)
    (correct : ∀ s∈ss, s.2=markMask 0 (2*numOfIndex s.1) w) :
    (periodMask b w ss).testBit j = (primeSegMask b w (ss.map Prod.fst)).testBit j := by
  have aux (st st' : Nat) (h : st.testBit j = st'.testBit j) :
      (periodGo b w st ss).testBit j = (primeSegGo b w st' (ss.map Prod.fst)).testBit j := by
    induction ss generalizing st st' with
    | nil => exact h
    | cons s ss ih =>
      cases s with
      | mk k m =>
        apply ih (fun s hs => correct s (List.mem_cons_of_mem _ hs))
        have hc := correct (k,m) (List.mem_cons_self)
        change m = markMask 0 (2*numOfIndex k) w at hc
        have hs : 0 < 2*numOfIndex k := by unfold numOfIndex; omega
        have hper (i : Nat) (h : i<w) : m.testBit i = true ↔ ∃ t, i=2*numOfIndex k*t := by
          rw [hc,testBit_markMask hs,and_iff_right h]
          simp
        simp only [periodClear,segmentClear,testBit_clear hj,Nat.testBit_or,h,
          shiftedPeriod_agrees hs hj hper]
  exact aux _ _ rfl

end OMA.PrimeGapSieve

-- Source module Period4224
namespace OMA.PrimeGapSieve

def periodBlock0 : List (Nat × Nat) := [
(1, 0x100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401),
(2, 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001),
(3, 0x4000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001),
(4, 0x1000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001),
(5, 0x10000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001),
(6, 0x40000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001),
(7, 0x400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001),
(9, 0x1000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000000000000100000000000000400000000000001),
(10, 0x10000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001),
(12, 0x40000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000100000000000000000040000000000000000010000000000000000004000000000000000001),
(13, 0x40000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001000000000000000000004000000000000000000010000000000000000000040000000000000000000100000000000000000000400000000000000000001),
(14, 0x4000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000100000000000000000000040000000000000000000010000000000000000000004000000000000000000001),
(15, 0x100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001000000000000000000000004000000000000000000000010000000000000000000000040000000000000000000000100000000000000000000000400000000000000000000001),
(17, 0x40000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001000000000000000000000000004000000000000000000000000010000000000000000000000000040000000000000000000000000100000000000000000000000000400000000000000000000000001),
(19, 0x4000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001000000000000000000000000000004000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001000000000000000000000000000004000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001000000000000000000000000000004000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001000000000000000000000000000004000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001000000000000000000000000000004000000000000000000000000000010000000000000000000000000000040000000000000000000000000000100000000000000000000000000000400000000000000000000000000001),
(20, 0x100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000040000000000000000000000000000010000000000000000000000000000004000000000000000000000000000001),
(22, 0x4000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000001),
(23, 0x4000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000001),
(24, 0x100000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000400000000000000000000000000000000000100000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000400000000000000000000000000000000000100000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000400000000000000000000000000000000000100000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000400000000000000000000000000000000000100000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001),
(26, 0x10000000000000000000000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000001),
(27, 0x400000000000000000000000000000000000000001000000000000000000000000000000000000000004000000000000000000000000000000000000000010000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000000000000000000004000000000000000000000000000000000000000010000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000000000000000000004000000000000000000000000000000000000000010000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000000000000000000004000000000000000000000000000000000000000010000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000001),
(29, 0x4000000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000000000000000000000000000000000000004000000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000000000000000000000000000000000000004000000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000000000000000000000000000000000000004000000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000001),
(32, 0x40000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000001),
(33, 0x100000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001),
(34, 0x10000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000001),
(35, 0x400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000001),
(36, 0x4000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000001),
(37, 0x1000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001),
(42, 0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000001),
(43, 0x10000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001),
(45, 0x40000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000001),
(46, 0x40000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000001)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock0_correct : periodBlock0.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock1 : List (Nat × Nat) := [
(49, 0x100000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000001),
(50, 0x4000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001),
(52, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000001),
(54, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(55, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(57, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(59, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(60, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(63, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(64, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(65, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(66, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(70, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(74, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(75, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(76, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(77, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(79, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(80, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(83, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(85, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(87, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(89, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(90, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(92, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(93, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(94, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(97, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(102, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(103, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(104, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(105, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock1_correct : periodBlock1.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock2 : List (Nat × Nat) := [
(110, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(112, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(115, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(116, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(117, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(119, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(122, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(124, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(126, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(127, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(129, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(132, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(133, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(136, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(139, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(140, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(143, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(144, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(146, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(147, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(149, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(152, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(153, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(154, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(155, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(159, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(162, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(163, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(166, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(167, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(169, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(173, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock2_correct : periodBlock2.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock3 : List (Nat × Nat) := [
(174, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
(180, 1 + 2^1082 + 2^2164 + 2^3246),
(182, 1 + 2^1094 + 2^2188 + 2^3282),
(185, 1 + 2^1114 + 2^2228 + 2^3342),
(187, 1 + 2^1126 + 2^2252 + 2^3378),
(189, 1 + 2^1138 + 2^2276 + 2^3414),
(190, 1 + 2^1142 + 2^2284 + 2^3426),
(192, 1 + 2^1154 + 2^2308 + 2^3462),
(195, 1 + 2^1174 + 2^2348 + 2^3522),
(197, 1 + 2^1186 + 2^2372 + 2^3558),
(199, 1 + 2^1198 + 2^2396 + 2^3594),
(200, 1 + 2^1202 + 2^2404 + 2^3606),
(202, 1 + 2^1214 + 2^2428 + 2^3642),
(204, 1 + 2^1226 + 2^2452 + 2^3678),
(205, 1 + 2^1234 + 2^2468 + 2^3702),
(206, 1 + 2^1238 + 2^2476 + 2^3714),
(210, 1 + 2^1262 + 2^2524 + 2^3786),
(213, 1 + 2^1282 + 2^2564 + 2^3846),
(214, 1 + 2^1286 + 2^2572 + 2^3858),
(215, 1 + 2^1294 + 2^2588 + 2^3882),
(217, 1 + 2^1306 + 2^2612 + 2^3918),
(219, 1 + 2^1318 + 2^2636 + 2^3954),
(220, 1 + 2^1322 + 2^2644 + 2^3966),
(224, 1 + 2^1346 + 2^2692 + 2^4038),
(225, 1 + 2^1354 + 2^2708 + 2^4062),
(227, 1 + 2^1366 + 2^2732 + 2^4098),
(230, 1 + 2^1382 + 2^2764 + 2^4146),
(233, 1 + 2^1402 + 2^2804 + 2^4206),
(236, 1 + 2^1418 + 2^2836),
(239, 1 + 2^1438 + 2^2876),
(242, 1 + 2^1454 + 2^2908),
(244, 1 + 2^1466 + 2^2932)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock3_correct : periodBlock3.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock4 : List (Nat × Nat) := [
(246, 1 + 2^1478 + 2^2956),
(247, 1 + 2^1486 + 2^2972),
(250, 1 + 2^1502 + 2^3004),
(252, 1 + 2^1514 + 2^3028),
(253, 1 + 2^1522 + 2^3044),
(256, 1 + 2^1538 + 2^3076),
(257, 1 + 2^1546 + 2^3092),
(262, 1 + 2^1574 + 2^3148),
(265, 1 + 2^1594 + 2^3188),
(269, 1 + 2^1618 + 2^3236),
(270, 1 + 2^1622 + 2^3244),
(273, 1 + 2^1642 + 2^3284),
(274, 1 + 2^1646 + 2^3292),
(275, 1 + 2^1654 + 2^3308),
(276, 1 + 2^1658 + 2^3316),
(279, 1 + 2^1678 + 2^3356),
(284, 1 + 2^1706 + 2^3412),
(285, 1 + 2^1714 + 2^3428),
(286, 1 + 2^1718 + 2^3436),
(287, 1 + 2^1726 + 2^3452),
(292, 1 + 2^1754 + 2^3508),
(293, 1 + 2^1762 + 2^3524),
(294, 1 + 2^1766 + 2^3532),
(295, 1 + 2^1774 + 2^3548),
(302, 1 + 2^1814 + 2^3628),
(303, 1 + 2^1822 + 2^3644),
(306, 1 + 2^1838 + 2^3676),
(309, 1 + 2^1858 + 2^3716),
(312, 1 + 2^1874 + 2^3748),
(313, 1 + 2^1882 + 2^3764),
(315, 1 + 2^1894 + 2^3788),
(317, 1 + 2^1906 + 2^3812)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock4_correct : periodBlock4.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock5 : List (Nat × Nat) := [
(322, 1 + 2^1934 + 2^3868),
(323, 1 + 2^1942 + 2^3884),
(325, 1 + 2^1954 + 2^3908),
(327, 1 + 2^1966 + 2^3932),
(330, 1 + 2^1982 + 2^3964),
(332, 1 + 2^1994 + 2^3988),
(336, 1 + 2^2018 + 2^4036),
(337, 1 + 2^2026 + 2^4052),
(339, 1 + 2^2038 + 2^4076),
(340, 1 + 2^2042 + 2^4084),
(343, 1 + 2^2062 + 2^4124),
(344, 1 + 2^2066 + 2^4132),
(346, 1 + 2^2078 + 2^4156),
(349, 1 + 2^2098 + 2^4196),
(350, 1 + 2^2102 + 2^4204),
(353, 1 + 2^2122),
(354, 1 + 2^2126),
(356, 1 + 2^2138),
(362, 1 + 2^2174),
(363, 1 + 2^2182),
(364, 1 + 2^2186),
(365, 1 + 2^2194),
(367, 1 + 2^2206),
(369, 1 + 2^2218),
(372, 1 + 2^2234),
(374, 1 + 2^2246),
(376, 1 + 2^2258),
(383, 1 + 2^2302),
(384, 1 + 2^2306),
(387, 1 + 2^2326),
(390, 1 + 2^2342),
(393, 1 + 2^2362)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock5_correct : periodBlock5.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock6 : List (Nat × Nat) := [
(395, 1 + 2^2374),
(397, 1 + 2^2386),
(400, 1 + 2^2402),
(404, 1 + 2^2426),
(405, 1 + 2^2434),
(407, 1 + 2^2446),
(409, 1 + 2^2458),
(410, 1 + 2^2462),
(412, 1 + 2^2474),
(416, 1 + 2^2498),
(419, 1 + 2^2518),
(425, 1 + 2^2554),
(426, 1 + 2^2558),
(427, 1 + 2^2566),
(429, 1 + 2^2578),
(430, 1 + 2^2582),
(432, 1 + 2^2594),
(433, 1 + 2^2602),
(434, 1 + 2^2606),
(435, 1 + 2^2614),
(439, 1 + 2^2638),
(440, 1 + 2^2642),
(442, 1 + 2^2654),
(453, 1 + 2^2722),
(455, 1 + 2^2734),
(457, 1 + 2^2746),
(460, 1 + 2^2762),
(466, 1 + 2^2798),
(469, 1 + 2^2818),
(474, 1 + 2^2846),
(475, 1 + 2^2854),
(476, 1 + 2^2858)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock6_correct : periodBlock6.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock7 : List (Nat × Nat) := [
(477, 1 + 2^2866),
(479, 1 + 2^2878),
(482, 1 + 2^2894),
(483, 1 + 2^2902),
(484, 1 + 2^2906),
(486, 1 + 2^2918),
(490, 1 + 2^2942),
(493, 1 + 2^2962),
(494, 1 + 2^2966),
(495, 1 + 2^2974),
(496, 1 + 2^2978),
(497, 1 + 2^2986),
(499, 1 + 2^2998),
(503, 1 + 2^3022),
(507, 1 + 2^3046),
(510, 1 + 2^3062),
(514, 1 + 2^3086),
(516, 1 + 2^3098),
(517, 1 + 2^3106),
(519, 1 + 2^3118),
(522, 1 + 2^3134),
(523, 1 + 2^3142),
(526, 1 + 2^3158),
(527, 1 + 2^3166),
(532, 1 + 2^3194),
(533, 1 + 2^3202),
(535, 1 + 2^3214),
(536, 1 + 2^3218),
(537, 1 + 2^3226),
(539, 1 + 2^3238),
(540, 1 + 2^3242),
(542, 1 + 2^3254)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock7_correct : periodBlock7.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock8 : List (Nat × Nat) := [
(545, 1 + 2^3274),
(552, 1 + 2^3314),
(554, 1 + 2^3326),
(555, 1 + 2^3334),
(556, 1 + 2^3338),
(564, 1 + 2^3386),
(565, 1 + 2^3394),
(566, 1 + 2^3398),
(569, 1 + 2^3418),
(573, 1 + 2^3442),
(574, 1 + 2^3446),
(577, 1 + 2^3466),
(580, 1 + 2^3482),
(582, 1 + 2^3494),
(584, 1 + 2^3506),
(586, 1 + 2^3518),
(592, 1 + 2^3554),
(594, 1 + 2^3566),
(595, 1 + 2^3574),
(596, 1 + 2^3578),
(600, 1 + 2^3602),
(603, 1 + 2^3622),
(607, 1 + 2^3646),
(610, 1 + 2^3662),
(615, 1 + 2^3694),
(620, 1 + 2^3722),
(622, 1 + 2^3734),
(623, 1 + 2^3742),
(624, 1 + 2^3746),
(625, 1 + 2^3754),
(626, 1 + 2^3758),
(629, 1 + 2^3778)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock8_correct : periodBlock8.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock9 : List (Nat × Nat) := [
(633, 1 + 2^3802),
(635, 1 + 2^3814),
(637, 1 + 2^3826),
(643, 1 + 2^3862),
(644, 1 + 2^3866),
(649, 1 + 2^3898),
(650, 1 + 2^3902),
(657, 1 + 2^3946),
(659, 1 + 2^3958),
(662, 1 + 2^3974),
(664, 1 + 2^3986),
(665, 1 + 2^3994),
(666, 1 + 2^3998),
(667, 1 + 2^4006),
(670, 1 + 2^4022),
(672, 1 + 2^4034),
(675, 1 + 2^4054),
(676, 1 + 2^4058),
(679, 1 + 2^4078),
(684, 1 + 2^4106),
(687, 1 + 2^4126),
(689, 1 + 2^4138),
(693, 1 + 2^4162),
(694, 1 + 2^4166),
(695, 1 + 2^4174),
(696, 1 + 2^4178),
(699, 1 + 2^4198),
(703, 1 + 2^4222),
(704, 1),
(709, 1),
(710, 1),
(712, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock9_correct : periodBlock9.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock10 : List (Nat × Nat) := [
(713, 1),
(714, 1),
(717, 1),
(720, 1),
(726, 1),
(734, 1),
(735, 1),
(737, 1),
(740, 1),
(745, 1),
(746, 1),
(747, 1),
(750, 1),
(755, 1),
(756, 1),
(757, 1),
(760, 1),
(762, 1),
(764, 1),
(765, 1),
(769, 1),
(770, 1),
(777, 1),
(779, 1),
(780, 1),
(782, 1),
(783, 1),
(785, 1),
(790, 1),
(792, 1),
(793, 1),
(794, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock10_correct : periodBlock10.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock11 : List (Nat × Nat) := [
(796, 1),
(797, 1),
(799, 1),
(803, 1),
(805, 1),
(807, 1),
(812, 1),
(813, 1),
(815, 1),
(819, 1),
(822, 1),
(824, 1),
(825, 1),
(834, 1),
(840, 1),
(843, 1),
(846, 1),
(847, 1),
(849, 1),
(850, 1),
(852, 1),
(859, 1),
(863, 1),
(864, 1),
(869, 1),
(872, 1),
(873, 1),
(877, 1),
(882, 1),
(885, 1),
(886, 1),
(887, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock11_correct : periodBlock11.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock12 : List (Nat × Nat) := [
(890, 1),
(892, 1),
(894, 1),
(895, 1),
(896, 1),
(897, 1),
(899, 1),
(902, 1),
(903, 1),
(904, 1),
(906, 1),
(909, 1),
(910, 1),
(913, 1),
(916, 1),
(917, 1),
(922, 1),
(925, 1),
(929, 1),
(930, 1),
(932, 1),
(933, 1),
(934, 1),
(939, 1),
(944, 1),
(945, 1),
(947, 1),
(950, 1),
(952, 1),
(953, 1),
(959, 1),
(962, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock12_correct : periodBlock12.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock13 : List (Nat × Nat) := [
(965, 1),
(967, 1),
(969, 1),
(972, 1),
(975, 1),
(979, 1),
(984, 1),
(985, 1),
(987, 1),
(989, 1),
(990, 1),
(999, 1),
(1000, 1),
(1003, 1),
(1006, 1),
(1007, 1),
(1012, 1),
(1013, 1),
(1016, 1),
(1020, 1),
(1022, 1),
(1026, 1),
(1027, 1),
(1029, 1),
(1036, 1),
(1039, 1),
(1040, 1),
(1045, 1),
(1054, 1),
(1055, 1),
(1056, 1),
(1060, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock13_correct : periodBlock13.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock14 : List (Nat × Nat) := [
(1062, 1),
(1063, 1),
(1067, 1),
(1069, 1),
(1072, 1),
(1073, 1),
(1076, 1),
(1083, 1),
(1084, 1),
(1085, 1),
(1086, 1),
(1090, 1),
(1099, 1),
(1100, 1),
(1102, 1),
(1104, 1),
(1106, 1),
(1107, 1),
(1109, 1),
(1110, 1),
(1114, 1),
(1115, 1),
(1119, 1),
(1120, 1),
(1123, 1),
(1124, 1),
(1129, 1),
(1130, 1),
(1135, 1),
(1137, 1),
(1144, 1),
(1149, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock14_correct : periodBlock14.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock15 : List (Nat × Nat) := [
(1152, 1),
(1153, 1),
(1154, 1),
(1155, 1),
(1156, 1),
(1163, 1),
(1166, 1),
(1170, 1),
(1172, 1),
(1175, 1),
(1176, 1),
(1177, 1),
(1179, 1),
(1180, 1),
(1182, 1),
(1185, 1),
(1186, 1),
(1190, 1),
(1193, 1),
(1194, 1),
(1197, 1),
(1202, 1),
(1204, 1),
(1205, 1),
(1207, 1),
(1210, 1),
(1212, 1),
(1214, 1),
(1219, 1),
(1223, 1),
(1224, 1),
(1225, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock15_correct : periodBlock15.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periodBlock16 : List (Nat × Nat) := [
(1230, 1),
(1232, 1),
(1233, 1),
(1236, 1),
(1239, 1),
(1242, 1),
(1244, 1),
(1246, 1),
(1253, 1),
(1255, 1),
(1256, 1),
(1259, 1),
(1264, 1),
(1265, 1),
(1267, 1),
(1273, 1),
(1274, 1),
(1277, 1),
(1282, 1),
(1283, 1),
(1284, 1),
(1287, 1),
(1292, 1),
(1293, 1),
(1296, 1),
(1302, 1),
(1303, 1),
(1305, 1),
(1306, 1),
(1307, 1),
(1309, 1),
(1310, 1)
]
set_option maxRecDepth 4224 in
set_option maxHeartbeats 10000000 in
lemma periodBlock16_correct : periodBlock16.all (fun e => e.2 == markMask 0 (2*numOfIndex e.1) 4224) = true := by decide +kernel

def periods4224 : List (Nat × Nat) := periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16
set_option maxRecDepth 10000 in
theorem periods4224_indices : periods4224.map Prod.fst = primeSeeds := by rfl
theorem periods4224_correct (s) (h : s∈periods4224) : s.2 = markMask 0 (2*numOfIndex s.1) 4224 := by
  apply eq_of_beq
  apply (List.all_eq_true (p:=fun e : Nat×Nat => e.2 == markMask 0 (2*numOfIndex e.1) 4224)).mp _ _ h
  simp only [periods4224,List.all_append,periodBlock0_correct,periodBlock1_correct,periodBlock2_correct,periodBlock3_correct,periodBlock4_correct,periodBlock5_correct,periodBlock6_correct,periodBlock7_correct,periodBlock8_correct,periodBlock9_correct,periodBlock10_correct,periodBlock11_correct,periodBlock12_correct,periodBlock13_correct,periodBlock14_correct,periodBlock15_correct,periodBlock16_correct,Bool.and_self]
theorem period4224_spec (b j : Nat) (hj : j<4224) (hp : 0<b+j) (hr : numOfIndex (b+j)<3940^2) :
    (periodMask b 4224 periods4224).testBit j = true ↔ (numOfIndex (b+j)).Prime := by
  rw [periodMask_agrees periods4224 hj periods4224_correct,periods4224_indices]
  exact primeSeeds_mask_spec _ _ _ hj hp hr
end OMA.PrimeGapSieve

-- Source module FinalRows
/-! The 128 bits preceding each row contain the two primes needed to decide
    the first comparison within the row. -/

namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

def boundary (r : ℕ) := 4098 + 4096*r
def haloStart (r : ℕ) := 3970 + 4096*r

/-- The checker recomputes both endpoint coordinates. The halo count and the
    equality of coverage masks certify the hypotheses of signTape_spec. -/
def checkRow (r : ℕ) (s e : Checkpoint) : Bool :=
  let p := periodMask (haloStart r) 4224 periods4224
  let odd := odd4224
  let sg := signs p odd 64 1 0 ⟨0,0,0⟩
  let m : Tape := ⟨p >>> 128,sg.up >>> 128,sg.down >>> 128⟩
  decide (2 ≤ blockPop 7 p) &&
    decide ((p ^^^ sg.seen) >>> 128 = 0) &&
    decide (tapeStep m 12 s = e) &&
    checkFloor (-303) 12 m s.score

theorem checkRow_sound {r : ℕ} {s e : Checkpoint} (hr : r < 1260)
    (prev : CheckpointAt (boundary r) s) (ok : checkRow r s e = true) :
    CheckpointAt (boundary (r+1)) e := by
  let b := haloStart r
  let p := periodMask b 4224 periods4224
  let odd := odd4224
  let sg := signs p odd 64 1 0 ⟨0,0,0⟩
  let m := signTape p odd 128 64
  change (((decide (2 ≤ blockPop 7 p) && decide ((p ^^^ sg.seen) >>> 128 = 0)) &&
      decide (tapeStep m 12 s = e)) && checkFloor (-303) 12 m s.score) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨anchors, allSeen⟩, endEq⟩, safe⟩ := ok
  have pos : 0 < b := by dsimp [b,haloStart]; omega
  have even : b%2 = 0 := by dsimp [b,haloStart]; omega
  have valid : ∀ j < 128+4096, p.testBit j = true ↔ (numOfIndex (b+j)).Prime := by
    intro j hj
    apply period4224_spec b j hj (by omega)
    dsimp only [b,haloStart,numOfIndex]
    norm_num1
    omega
  have spec : TapeSpec m (b+128) 4096 :=
    signTape4096_spec pos even valid anchors allSeen
  have start : b+128 = boundary r := by dsimp [b,haloStart,boundary]; omega
  rw [start] at spec
  have result := checkpoint_step (k:=12) (ht:=by dsimp [boundary]; omega) prev spec endEq safe
  rwa [show boundary r + 2^12 = boundary (r+1) by dsimp [boundary]; omega] at result

end OMA.PrimeGapBits

-- Source module ScoreBatches
/-! Finite batches keep numerical checks small while their shared endpoints
link all 1,260 consecutive rows to the prefix beginning at index two. -/
namespace OMA.PrimeGapBits

def verifyScoreRows : ℕ → Checkpoint → List Checkpoint → Bool
  | _, _, [] => true
  | r, s, e::tail => checkRow r s e && verifyScoreRows (r+1) e tail

def finalCheckpoint (s : Checkpoint) : List Checkpoint → Checkpoint
  | [] => s
  | e::tail => finalCheckpoint e tail

theorem verifyScoreRows_sound (endpoints : List Checkpoint) {r : ℕ} {s : Checkpoint}
    (limit : r + endpoints.length ≤ 1260) (prev : CheckpointAt (boundary r) s)
    (cert : verifyScoreRows r s endpoints = true) :
    CheckpointAt (boundary (r+endpoints.length)) (finalCheckpoint s endpoints) := by
  induction endpoints generalizing r s with
  | nil => simpa only [List.length_nil,Nat.add_zero,finalCheckpoint] using prev
  | cons e tail ih =>
    simp only [verifyScoreRows,Bool.and_eq_true] at cert
    have eq : r+(e::tail).length = (r+1)+tail.length := by simp only [List.length_cons]; omega
    rw [eq] at limit ⊢
    exact ih limit (checkRow_sound (by omega) prev cert.1) cert.2

end OMA.PrimeGapBits

-- Source module PrefixData
/-! Small literal mask and certified scoring of the initial 4,096 odd-residue candidates. -/
namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve
def prefixBits : Nat := 0x4ca66212801ca02ec0605c03029946b0a9030174a8b80111864c0808c0d20181215a3034222908604d1128d300840e6411c0b1990202528498051a16a500249042d183035130ac81201846243c0e0120442e498872b02208cb2681362681806005049a14311a2c523460b460498451b4420032890a2b81e6950a05c3209c08628b148d0d0510125887601a24d0050389a630304ad152cca1470984903948801431b0064a40450f0d02e641134202a4e894205840118d2283d088a80c01c434334c0b0431ac66ca926c1a0850404186464200b4970a412068a02443128d2b6600b211a84f0266180c259946841120da7048024c18140495694aa625a904d3809126489950b483028042302866db14a93005c0a4d09f610024d4036383a05d1d2a803090a86880f044930a01562c12219b50e52e2508a4010c6f0120d822295b8415214603d0982b4188a09499004a66999a4041c2e116285816b881031bb04c270982c2681524d0e2152d099196e51207c840a186631b56011e04ca347008640b144c32601ac224a920d2c21d890c9972f53908c86205b24100d22c2a2dd0b6818d4e1384b01049d86278a42653d281860a89f42122474154989c074096ec332d1222f9172f0904a80163db8245ac4a926054af059966c52b0ac9303c3c279890cd352492c6b91d6a5a9418b323cb664cb52e50f09daa6f11e6b59b0fcb76bdbf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem prefixBits_ok : prefixBits = sieve 12295 111 >>> 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem prefix_scan_ok : scanWords 64 prefixBits 2 ⟨2,5,2,1,0⟩ = ⟨1469,12289,8,18,0⟩ := by decide +kernel

theorem prefix_valid : Valid (numOfIndex 4098) ⟨1469,12289,8,18,0⟩ := by
  have bits (j : Nat) : prefixBits.testBit j = (sieve 12295 111).testBit (2+j) := by
    rw [prefixBits_ok,Nat.testBit_shiftRight]

  exact prefix_scan_ok ▸ (scanWords_valid (bound:=12295) (sqrtBound:=111) (mask:=prefixBits)
    (t:=2) (words:=64) (s:=⟨2,5,2,1,0⟩) (by decide) (by decide) initial_seven
    (fun j hj => by unfold numOfIndex; omega) (fun j _ => bits j))

end OMA.PrimeGapBits

-- Source module Prefix4098
/-! Lift the verified small prime scan to an independent parallel-score checkpoint. -/
namespace OMA.PrimeGapBits
open OMA.PrimeGapSieve ParallelScore

private theorem checkpoint_of_valid (t : Nat) (s : State)
    (valid : Valid (numOfIndex t) s) (hlo : (-303:ℤ) ≤ s.low) :
    CheckpointAt t ⟨s.index,s.score⟩ := by
  obtain ⟨_,hc,_,_,hscore,hfloor⟩ := valid
  have idx : wheelIndex t = s.index := by
    change Nat.count Nat.Prime (numOfIndex t) - 1 = s.index
    rw [hc]
    omega
  refine ⟨idx,?_,?_⟩
  · change OeisA92243.a (wheelIndex t) = s.score
    rw [idx]
    exact hscore
  · intro n h
    exact hlo.trans (hfloor n (idx ▸ h))

theorem prefix_at_4098 : CheckpointAt 4098 ⟨1469,18⟩ :=
  checkpoint_of_valid 4098 ⟨1469,12289,8,18,0⟩ prefix_valid (by decide)

end OMA.PrimeGapBits

-- Source module FinalParallel
/-! Each numerical proof checks the next eight adjoining rows, with the final
shorter batch ending at the first checkpoint beyond one million primes. -/
namespace OMA.PrimeGapBits

theorem checkpoint0 : CheckpointAt (boundary 0) ⟨1469,18⟩ := prefix_at_4098

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint8 : CheckpointAt (boundary 8) ⟨10499, 52⟩ :=
  verifyScoreRows_sound [⟨2724, 22⟩, ⟨3907, 49⟩, ⟨5051, 32⟩, ⟨6179, 43⟩, ⟨7280, 42⟩, ⟨8363, 53⟩, ⟨9438, 66⟩, ⟨10499, 52⟩]
    (r:=0) (s:=⟨1469, 18⟩) (by decide) checkpoint0 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint16 : CheckpointAt (boundary 16) ⟨18709, 61⟩ :=
  verifyScoreRows_sound [⟨11553, 49⟩, ⟨12589, 70⟩, ⟨13631, 69⟩, ⟨14661, 74⟩, ⟨15669, 81⟩, ⟨16690, 59⟩, ⟨17704, 61⟩, ⟨18709, 61⟩]
    (r:=8) (s:=⟨10499, 52⟩) (by decide) checkpoint8 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint24 : CheckpointAt (boundary 24) ⟨26588, 24⟩ :=
  verifyScoreRows_sound [⟨19708, 38⟩, ⟨20709, 48⟩, ⟨21694, 39⟩, ⟨22677, 34⟩, ⟨23672, 26⟩, ⟨24650, 27⟩, ⟨25606, 37⟩, ⟨26588, 24⟩]
    (r:=16) (s:=⟨18709, 61⟩) (by decide) checkpoint16 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint32 : CheckpointAt (boundary 32) ⟨34261, 19⟩ :=
  verifyScoreRows_sound [⟨27566, 46⟩, ⟨28547, 51⟩, ⟨29503, 33⟩, ⟨30479, 28⟩, ⟨31430, 40⟩, ⟨32366, 41⟩, ⟨33334, 26⟩, ⟨34261, 19⟩]
    (r:=24) (s:=⟨26588, 24⟩) (by decide) checkpoint24 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint40 : CheckpointAt (boundary 40) ⟨41816, -6⟩ :=
  verifyScoreRows_sound [⟨35213, 41⟩, ⟨36168, 23⟩, ⟨37125, 29⟩, ⟨38056, 25⟩, ⟨38979, 16⟩, ⟨39948, 17⟩, ⟨40882, 17⟩, ⟨41816, -6⟩]
    (r:=32) (s:=⟨34261, 19⟩) (by decide) checkpoint32 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint48 : CheckpointAt (boundary 48) ⟨49257, 42⟩ :=
  verifyScoreRows_sound [⟨42744, 2⟩, ⟨43702, 22⟩, ⟨44622, 21⟩, ⟨45543, 29⟩, ⟨46462, 29⟩, ⟨47401, 24⟩, ⟨48340, 58⟩, ⟨49257, 42⟩]
    (r:=40) (s:=⟨41816, -6⟩) (by decide) checkpoint40 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint56 : CheckpointAt (boundary 56) ⟨56575, 54⟩ :=
  verifyScoreRows_sound [⟨50184, 61⟩, ⟨51101, 65⟩, ⟨51999, 40⟩, ⟨52914, 47⟩, ⟨53828, 58⟩, ⟨54748, 46⟩, ⟨55672, 41⟩, ⟨56575, 54⟩]
    (r:=48) (s:=⟨49257, 42⟩) (by decide) checkpoint48 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint64 : CheckpointAt (boundary 64) ⟨63863, 52⟩ :=
  verifyScoreRows_sound [⟨57509, 51⟩, ⟨58417, 62⟩, ⟨59323, 53⟩, ⟨60208, 24⟩, ⟨61124, 19⟩, ⟨62044, 19⟩, ⟨62946, 42⟩, ⟨63863, 52⟩]
    (r:=56) (s:=⟨56575, 54⟩) (by decide) checkpoint56 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint72 : CheckpointAt (boundary 72) ⟨71064, 59⟩ :=
  verifyScoreRows_sound [⟨64760, 60⟩, ⟨65667, 43⟩, ⟨66569, 44⟩, ⟨67462, 36⟩, ⟨68355, 43⟩, ⟨69274, 79⟩, ⟨70168, 71⟩, ⟨71064, 59⟩]
    (r:=64) (s:=⟨63863, 52⟩) (by decide) checkpoint64 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint80 : CheckpointAt (boundary 80) ⟨78155, 69⟩ :=
  verifyScoreRows_sound [⟨71971, 87⟩, ⟨72848, 91⟩, ⟨73747, 64⟩, ⟨74640, 69⟩, ⟨75506, 62⟩, ⟨76400, 64⟩, ⟨77278, 73⟩, ⟨78155, 69⟩]
    (r:=72) (s:=⟨71064, 59⟩) (by decide) checkpoint72 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint88 : CheckpointAt (boundary 88) ⟨85252, 124⟩ :=
  verifyScoreRows_sound [⟨79062, 52⟩, ⟨79967, 81⟩, ⟨80844, 87⟩, ⟨81736, 88⟩, ⟨82604, 77⟩, ⟨83477, 84⟩, ⟨84378, 118⟩, ⟨85252, 124⟩]
    (r:=80) (s:=⟨78155, 69⟩) (by decide) checkpoint80 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint96 : CheckpointAt (boundary 96) ⟨92362, 132⟩ :=
  verifyScoreRows_sound [⟨86151, 145⟩, ⟨87053, 159⟩, ⟨87918, 144⟩, ⟨88795, 150⟩, ⟨89666, 133⟩, ⟨90579, 140⟩, ⟨91465, 152⟩, ⟨92362, 132⟩]
    (r:=88) (s:=⟨85252, 124⟩) (by decide) checkpoint88 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint104 : CheckpointAt (boundary 104) ⟨99348, 136⟩ :=
  verifyScoreRows_sound [⟨93229, 127⟩, ⟨94091, 100⟩, ⟨94963, 103⟩, ⟨95820, 126⟩, ⟨96694, 139⟩, ⟨97587, 147⟩, ⟨98460, 126⟩, ⟨99348, 136⟩]
    (r:=96) (s:=⟨92362, 132⟩) (by decide) checkpoint96 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint112 : CheckpointAt (boundary 112) ⟨106285, 110⟩ :=
  verifyScoreRows_sound [⟨100204, 139⟩, ⟨101066, 131⟩, ⟨101952, 146⟩, ⟨102807, 109⟩, ⟨103669, 121⟩, ⟨104542, 120⟩, ⟨105407, 115⟩, ⟨106285, 110⟩]
    (r:=104) (s:=⟨99348, 136⟩) (by decide) checkpoint104 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint120 : CheckpointAt (boundary 120) ⟨113230, 124⟩ :=
  verifyScoreRows_sound [⟨107178, 129⟩, ⟨108039, 125⟩, ⟨108869, 121⟩, ⟨109764, 132⟩, ⟨110629, 106⟩, ⟨111504, 113⟩, ⟨112362, 118⟩, ⟨113230, 124⟩]
    (r:=112) (s:=⟨106285, 110⟩) (by decide) checkpoint112 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint128 : CheckpointAt (boundary 128) ⟨120113, 35⟩ :=
  verifyScoreRows_sound [⟨114099, 100⟩, ⟨114992, 98⟩, ⟨115841, 82⟩, ⟨116683, 68⟩, ⟨117541, 63⟩, ⟨118414, 61⟩, ⟨119268, 58⟩, ⟨120113, 35⟩]
    (r:=120) (s:=⟨113230, 124⟩) (by decide) checkpoint120 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint136 : CheckpointAt (boundary 136) ⟨126985, -11⟩ :=
  verifyScoreRows_sound [⟨120955, 4⟩, ⟨121826, -24⟩, ⟨122681, -18⟩, ⟨123563, -14⟩, ⟨124402, -10⟩, ⟨125260, -14⟩, ⟨126128, -14⟩, ⟨126985, -11⟩]
    (r:=128) (s:=⟨120113, 35⟩) (by decide) checkpoint128 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint144 : CheckpointAt (boundary 144) ⟨133799, -55⟩ :=
  verifyScoreRows_sound [⟨127828, 6⟩, ⟨128698, -17⟩, ⟨129549, -31⟩, ⟨130386, -21⟩, ⟨131234, -43⟩, ⟨132108, -43⟩, ⟨132937, -61⟩, ⟨133799, -55⟩]
    (r:=136) (s:=⟨126985, -11⟩) (by decide) checkpoint136 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint152 : CheckpointAt (boundary 152) ⟨140643, -80⟩ :=
  verifyScoreRows_sound [⟨134651, -61⟩, ⟨135510, -62⟩, ⟨136360, -71⟩, ⟨137231, -56⟩, ⟨138069, -78⟩, ⟨138930, -70⟩, ⟨139801, -93⟩, ⟨140643, -80⟩]
    (r:=144) (s:=⟨133799, -55⟩) (by decide) checkpoint144 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint160 : CheckpointAt (boundary 160) ⟨147414, -76⟩ :=
  verifyScoreRows_sound [⟨141505, -80⟩, ⟨142340, -48⟩, ⟨143209, -59⟩, ⟨144065, -58⟩, ⟨144917, -82⟩, ⟨145759, -98⟩, ⟨146604, -92⟩, ⟨147414, -76⟩]
    (r:=152) (s:=⟨140643, -80⟩) (by decide) checkpoint152 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint168 : CheckpointAt (boundary 168) ⟨154214, -93⟩ :=
  verifyScoreRows_sound [⟨148273, -63⟩, ⟨149134, -84⟩, ⟨150004, -81⟩, ⟨150842, -85⟩, ⟨151692, -96⟩, ⟨152526, -100⟩, ⟨153384, -113⟩, ⟨154214, -93⟩]
    (r:=160) (s:=⟨147414, -76⟩) (by decide) checkpoint160 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint176 : CheckpointAt (boundary 176) ⟨160971, -160⟩ :=
  verifyScoreRows_sound [⟨155063, -104⟩, ⟨155899, -138⟩, ⟨156741, -140⟩, ⟨157580, -131⟩, ⟨158432, -130⟩, ⟨159271, -109⟩, ⟨160143, -143⟩, ⟨160971, -160⟩]
    (r:=168) (s:=⟨154214, -93⟩) (by decide) checkpoint168 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint184 : CheckpointAt (boundary 184) ⟨167710, -174⟩ :=
  verifyScoreRows_sound [⟨161807, -123⟩, ⟨162635, -114⟩, ⟨163487, -102⟩, ⟨164300, -116⟩, ⟨165165, -137⟩, ⟨165998, -133⟩, ⟨166848, -155⟩, ⟨167710, -174⟩]
    (r:=176) (s:=⟨160971, -160⟩) (by decide) checkpoint176 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint192 : CheckpointAt (boundary 192) ⟨174351, -138⟩ :=
  verifyScoreRows_sound [⟨168520, -159⟩, ⟨169358, -166⟩, ⟨170207, -164⟩, ⟨171020, -147⟩, ⟨171851, -120⟩, ⟨172671, -121⟩, ⟨173513, -143⟩, ⟨174351, -138⟩]
    (r:=184) (s:=⟨167710, -174⟩) (by decide) checkpoint184 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint200 : CheckpointAt (boundary 200) ⟨181029, -145⟩ :=
  verifyScoreRows_sound [⟨175191, -134⟩, ⟨176019, -120⟩, ⟨176860, -137⟩, ⟨177698, -118⟩, ⟨178522, -146⟩, ⟨179357, -143⟩, ⟨180196, -137⟩, ⟨181029, -145⟩]
    (r:=192) (s:=⟨174351, -138⟩) (by decide) checkpoint192 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint208 : CheckpointAt (boundary 208) ⟨187695, -230⟩ :=
  verifyScoreRows_sound [⟨181858, -173⟩, ⟨182692, -199⟩, ⟨183535, -232⟩, ⟨184354, -235⟩, ⟨185217, -245⟩, ⟨186028, -241⟩, ⟨186865, -212⟩, ⟨187695, -230⟩]
    (r:=200) (s:=⟨181029, -145⟩) (by decide) checkpoint200 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint216 : CheckpointAt (boundary 216) ⟨194386, -276⟩ :=
  verifyScoreRows_sound [⟨188537, -264⟩, ⟨189384, -247⟩, ⟨190209, -243⟩, ⟨191047, -259⟩, ⟨191853, -288⟩, ⟨192704, -289⟩, ⟨193541, -291⟩, ⟨194386, -276⟩]
    (r:=208) (s:=⟨187695, -230⟩) (by decide) checkpoint208 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint224 : CheckpointAt (boundary 224) ⟨200993, -254⟩ :=
  verifyScoreRows_sound [⟨195190, -265⟩, ⟨196035, -237⟩, ⟨196860, -231⟩, ⟨197712, -235⟩, ⟨198520, -225⟩, ⟨199338, -212⟩, ⟨200168, -235⟩, ⟨200993, -254⟩]
    (r:=216) (s:=⟨194386, -276⟩) (by decide) checkpoint216 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint232 : CheckpointAt (boundary 232) ⟨207652, -258⟩ :=
  verifyScoreRows_sound [⟨201818, -245⟩, ⟨202641, -227⟩, ⟨203469, -208⟩, ⟨204339, -222⟩, ⟨205176, -223⟩, ⟨206020, -233⟩, ⟨206842, -232⟩, ⟨207652, -258⟩]
    (r:=224) (s:=⟨200993, -254⟩) (by decide) checkpoint224 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint240 : CheckpointAt (boundary 240) ⟨214201, -229⟩ :=
  verifyScoreRows_sound [⟨208476, -255⟩, ⟨209287, -233⟩, ⟨210105, -238⟩, ⟨210931, -245⟩, ⟨211764, -241⟩, ⟨212582, -240⟩, ⟨213389, -232⟩, ⟨214201, -229⟩]
    (r:=232) (s:=⟨207652, -258⟩) (by decide) checkpoint232 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint248 : CheckpointAt (boundary 248) ⟨220780, -188⟩ :=
  verifyScoreRows_sound [⟨215042, -228⟩, ⟨215879, -244⟩, ⟨216702, -222⟩, ⟨217521, -224⟩, ⟨218337, -227⟩, ⟨219156, -206⟩, ⟨219972, -196⟩, ⟨220780, -188⟩]
    (r:=240) (s:=⟨214201, -229⟩) (by decide) checkpoint240 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint256 : CheckpointAt (boundary 256) ⟨227391, -183⟩ :=
  verifyScoreRows_sound [⟨221603, -178⟩, ⟨222434, -184⟩, ⟨223283, -205⟩, ⟨224093, -191⟩, ⟨224922, -171⟩, ⟨225740, -195⟩, ⟨226548, -194⟩, ⟨227391, -183⟩]
    (r:=248) (s:=⟨220780, -188⟩) (by decide) checkpoint248 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint264 : CheckpointAt (boundary 264) ⟨233991, -196⟩ :=
  verifyScoreRows_sound [⟨228198, -180⟩, ⟨229021, -165⟩, ⟨229861, -165⟩, ⟨230705, -155⟩, ⟨231538, -162⟩, ⟨232353, -182⟩, ⟨233181, -198⟩, ⟨233991, -196⟩]
    (r:=256) (s:=⟨227391, -183⟩) (by decide) checkpoint256 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint272 : CheckpointAt (boundary 272) ⟨240524, -149⟩ :=
  verifyScoreRows_sound [⟨234824, -196⟩, ⟨235645, -199⟩, ⟨236465, -180⟩, ⟨237258, -169⟩, ⟨238089, -152⟩, ⟨238911, -177⟩, ⟨239725, -150⟩, ⟨240524, -149⟩]
    (r:=264) (s:=⟨233991, -196⟩) (by decide) checkpoint264 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint280 : CheckpointAt (boundary 280) ⟨247093, -147⟩ :=
  verifyScoreRows_sound [⟨241325, -134⟩, ⟨242158, -145⟩, ⟨242977, -177⟩, ⟨243800, -191⟩, ⟨244630, -189⟩, ⟨245447, -167⟩, ⟨246281, -165⟩, ⟨247093, -147⟩]
    (r:=272) (s:=⟨240524, -149⟩) (by decide) checkpoint272 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint288 : CheckpointAt (boundary 288) ⟨253490, -126⟩ :=
  verifyScoreRows_sound [⟨247886, -127⟩, ⟨248683, -145⟩, ⟨249467, -132⟩, ⟨250269, -133⟩, ⟨251098, -136⟩, ⟨251882, -137⟩, ⟨252687, -125⟩, ⟨253490, -126⟩]
    (r:=280) (s:=⟨247093, -147⟩) (by decide) checkpoint280 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint296 : CheckpointAt (boundary 296) ⟨260036, -29⟩ :=
  verifyScoreRows_sound [⟨254308, -121⟩, ⟨255116, -103⟩, ⟨255943, -70⟩, ⟨256747, -35⟩, ⟨257598, -25⟩, ⟨258437, -7⟩, ⟨259243, -10⟩, ⟨260036, -29⟩]
    (r:=288) (s:=⟨253490, -126⟩) (by decide) checkpoint288 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint304 : CheckpointAt (boundary 304) ⟨266564, -6⟩ :=
  verifyScoreRows_sound [⟨260824, -10⟩, ⟨261654, -10⟩, ⟨262479, -13⟩, ⟨263304, -8⟩, ⟨264105, -26⟩, ⟨264931, -30⟩, ⟨265772, -17⟩, ⟨266564, -6⟩]
    (r:=296) (s:=⟨260036, -29⟩) (by decide) checkpoint296 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint312 : CheckpointAt (boundary 312) ⟨273059, 58⟩ :=
  verifyScoreRows_sound [⟨267395, -14⟩, ⟨268163, -9⟩, ⟨268983, 4⟩, ⟨269778, 30⟩, ⟨270586, 47⟩, ⟨271432, 30⟩, ⟨272243, 53⟩, ⟨273059, 58⟩]
    (r:=304) (s:=⟨266564, -6⟩) (by decide) checkpoint304 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint320 : CheckpointAt (boundary 320) ⟨279547, 29⟩ :=
  verifyScoreRows_sound [⟨273864, 76⟩, ⟨274666, 48⟩, ⟨275466, 34⟩, ⟨276300, 40⟩, ⟨277094, 33⟩, ⟨277912, 36⟩, ⟨278736, 18⟩, ⟨279547, 29⟩]
    (r:=312) (s:=⟨273059, 58⟩) (by decide) checkpoint312 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint328 : CheckpointAt (boundary 328) ⟨286000, 77⟩ :=
  verifyScoreRows_sound [⟨280352, 34⟩, ⟨281132, 41⟩, ⟨281954, 59⟩, ⟨282743, 60⟩, ⟨283521, 47⟩, ⟨284349, 43⟩, ⟨285162, 65⟩, ⟨286000, 77⟩]
    (r:=320) (s:=⟨279547, 29⟩) (by decide) checkpoint320 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint336 : CheckpointAt (boundary 336) ⟨292415, 88⟩ :=
  verifyScoreRows_sound [⟨286808, 106⟩, ⟨287609, 125⟩, ⟨288429, 139⟩, ⟨289232, 143⟩, ⟨290035, 122⟩, ⟨290852, 129⟩, ⟨291639, 93⟩, ⟨292415, 88⟩]
    (r:=328) (s:=⟨286000, 77⟩) (by decide) checkpoint328 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint344 : CheckpointAt (boundary 344) ⟨298874, 132⟩ :=
  verifyScoreRows_sound [⟨293227, 99⟩, ⟨294068, 109⟩, ⟨294846, 122⟩, ⟨295684, 129⟩, ⟨296489, 135⟩, ⟨297295, 122⟩, ⟨298101, 103⟩, ⟨298874, 132⟩]
    (r:=336) (s:=⟨292415, 88⟩) (by decide) checkpoint336 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint352 : CheckpointAt (boundary 352) ⟨305296, 174⟩ :=
  verifyScoreRows_sound [⟨299696, 140⟩, ⟨300505, 153⟩, ⟨301297, 160⟩, ⟨302083, 162⟩, ⟨302880, 159⟩, ⟨303688, 162⟩, ⟨304472, 167⟩, ⟨305296, 174⟩]
    (r:=344) (s:=⟨298874, 132⟩) (by decide) checkpoint344 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint360 : CheckpointAt (boundary 360) ⟨311714, 189⟩ :=
  verifyScoreRows_sound [⟨306081, 197⟩, ⟨306869, 200⟩, ⟨307696, 196⟩, ⟨308491, 192⟩, ⟨309274, 181⟩, ⟨310070, 194⟩, ⟨310902, 211⟩, ⟨311714, 189⟩]
    (r:=352) (s:=⟨305296, 174⟩) (by decide) checkpoint352 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint368 : CheckpointAt (boundary 368) ⟨318156, 247⟩ :=
  verifyScoreRows_sound [⟨312548, 192⟩, ⟨313359, 216⟩, ⟨314160, 231⟩, ⟨314976, 255⟩, ⟨315785, 264⟩, ⟨316580, 258⟩, ⟨317367, 254⟩, ⟨318156, 247⟩]
    (r:=360) (s:=⟨311714, 189⟩) (by decide) checkpoint360 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint376 : CheckpointAt (boundary 376) ⟨324563, 273⟩ :=
  verifyScoreRows_sound [⟨318950, 252⟩, ⟨319750, 243⟩, ⟨320568, 218⟩, ⟨321362, 249⟩, ⟨322168, 243⟩, ⟨322967, 241⟩, ⟨323777, 230⟩, ⟨324563, 273⟩]
    (r:=368) (s:=⟨318156, 247⟩) (by decide) checkpoint368 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint384 : CheckpointAt (boundary 384) ⟨330971, 265⟩ :=
  verifyScoreRows_sound [⟨325358, 274⟩, ⟨326139, 280⟩, ⟨326951, 308⟩, ⟨327763, 307⟩, ⟨328569, 298⟩, ⟨329378, 267⟩, ⟨330176, 273⟩, ⟨330971, 265⟩]
    (r:=376) (s:=⟨324563, 273⟩) (by decide) checkpoint376 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint392 : CheckpointAt (boundary 392) ⟨337332, 261⟩ :=
  verifyScoreRows_sound [⟨331789, 270⟩, ⟨332564, 273⟩, ⟨333367, 286⟩, ⟨334146, 260⟩, ⟨334937, 261⟩, ⟨335754, 252⟩, ⟨336537, 252⟩, ⟨337332, 261⟩]
    (r:=384) (s:=⟨330971, 265⟩) (by decide) checkpoint384 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint400 : CheckpointAt (boundary 400) ⟨343771, 172⟩ :=
  verifyScoreRows_sound [⟨338149, 258⟩, ⟨338946, 227⟩, ⟨339741, 235⟩, ⟨340537, 218⟩, ⟨341359, 193⟩, ⟨342194, 184⟩, ⟨342977, 177⟩, ⟨343771, 172⟩]
    (r:=392) (s:=⟨337332, 261⟩) (by decide) checkpoint392 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint408 : CheckpointAt (boundary 408) ⟨350167, 97⟩ :=
  verifyScoreRows_sound [⟨344568, 167⟩, ⟨345365, 118⟩, ⟨346173, 117⟩, ⟨346980, 89⟩, ⟨347796, 83⟩, ⟨348593, 83⟩, ⟨349372, 102⟩, ⟨350167, 97⟩]
    (r:=400) (s:=⟨343771, 172⟩) (by decide) checkpoint400 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint416 : CheckpointAt (boundary 416) ⟨356526, 152⟩ :=
  verifyScoreRows_sound [⟨350961, 107⟩, ⟨351740, 103⟩, ⟨352552, 101⟩, ⟨353340, 85⟩, ⟨354150, 116⟩, ⟨354939, 123⟩, ⟨355719, 139⟩, ⟨356526, 152⟩]
    (r:=408) (s:=⟨350167, 97⟩) (by decide) checkpoint408 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint424 : CheckpointAt (boundary 424) ⟨362876, 184⟩ :=
  verifyScoreRows_sound [⟨357323, 167⟩, ⟨358109, 172⟩, ⟨358906, 165⟩, ⟨359701, 169⟩, ⟨360474, 187⟩, ⟨361261, 189⟩, ⟨362074, 194⟩, ⟨362876, 184⟩]
    (r:=416) (s:=⟨356526, 152⟩) (by decide) checkpoint416 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint432 : CheckpointAt (boundary 432) ⟨369234, 137⟩ :=
  verifyScoreRows_sound [⟨363671, 181⟩, ⟨364473, 175⟩, ⟨365268, 167⟩, ⟨366074, 157⟩, ⟨366849, 158⟩, ⟨367660, 162⟩, ⟨368456, 145⟩, ⟨369234, 137⟩]
    (r:=424) (s:=⟨362876, 184⟩) (by decide) checkpoint424 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint440 : CheckpointAt (boundary 440) ⟨375572, 131⟩ :=
  verifyScoreRows_sound [⟨370029, 140⟩, ⟨370828, 168⟩, ⟨371616, 176⟩, ⟨372404, 177⟩, ⟨373209, 164⟩, ⟨374001, 168⟩, ⟨374777, 157⟩, ⟨375572, 131⟩]
    (r:=432) (s:=⟨369234, 137⟩) (by decide) checkpoint432 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint448 : CheckpointAt (boundary 448) ⟨381905, 145⟩ :=
  verifyScoreRows_sound [⟨376378, 143⟩, ⟨377156, 130⟩, ⟨377956, 151⟩, ⟨378759, 152⟩, ⟨379530, 173⟩, ⟨380315, 167⟩, ⟨381112, 159⟩, ⟨381905, 145⟩]
    (r:=440) (s:=⟨375572, 131⟩) (by decide) checkpoint440 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint456 : CheckpointAt (boundary 456) ⟨388190, 183⟩ :=
  verifyScoreRows_sound [⟨382665, 145⟩, ⟨383477, 139⟩, ⟨384249, 165⟩, ⟨385029, 164⟩, ⟨385818, 168⟩, ⟨386613, 182⟩, ⟨387407, 197⟩, ⟨388190, 183⟩]
    (r:=448) (s:=⟨381905, 145⟩) (by decide) checkpoint448 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint464 : CheckpointAt (boundary 464) ⟨394502, 183⟩ :=
  verifyScoreRows_sound [⟨388979, 176⟩, ⟨389763, 183⟩, ⟨390543, 161⟩, ⟨391326, 145⟩, ⟨392109, 143⟩, ⟨392887, 148⟩, ⟨393710, 183⟩, ⟨394502, 183⟩]
    (r:=456) (s:=⟨388190, 183⟩) (by decide) checkpoint456 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint472 : CheckpointAt (boundary 472) ⟨400788, 186⟩ :=
  verifyScoreRows_sound [⟨395298, 198⟩, ⟨396066, 192⟩, ⟨396867, 190⟩, ⟨397656, 187⟩, ⟨398425, 194⟩, ⟨399198, 215⟩, ⟨399987, 200⟩, ⟨400788, 186⟩]
    (r:=464) (s:=⟨394502, 183⟩) (by decide) checkpoint464 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint480 : CheckpointAt (boundary 480) ⟨407111, 212⟩ :=
  verifyScoreRows_sound [⟨401569, 177⟩, ⟨402344, 205⟩, ⟨403146, 201⟩, ⟨403929, 194⟩, ⟨404713, 229⟩, ⟨405521, 225⟩, ⟨406314, 228⟩, ⟨407111, 212⟩]
    (r:=472) (s:=⟨400788, 186⟩) (by decide) checkpoint472 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint488 : CheckpointAt (boundary 488) ⟨413429, 170⟩ :=
  verifyScoreRows_sound [⟨407930, 187⟩, ⟨408724, 160⟩, ⟨409507, 164⟩, ⟨410289, 161⟩, ⟨411067, 145⟩, ⟨411838, 143⟩, ⟨412628, 135⟩, ⟨413429, 170⟩]
    (r:=480) (s:=⟨407111, 212⟩) (by decide) checkpoint480 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint496 : CheckpointAt (boundary 496) ⟨419706, 297⟩ :=
  verifyScoreRows_sound [⟨414220, 172⟩, ⟨415021, 199⟩, ⟨415781, 190⟩, ⟨416571, 217⟩, ⟨417338, 245⟩, ⟨418133, 260⟩, ⟨418898, 273⟩, ⟨419706, 297⟩]
    (r:=488) (s:=⟨413429, 170⟩) (by decide) checkpoint488 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint504 : CheckpointAt (boundary 504) ⟨426001, 352⟩ :=
  verifyScoreRows_sound [⟨420500, 304⟩, ⟨421277, 318⟩, ⟨422062, 328⟩, ⟨422855, 334⟩, ⟨423652, 333⟩, ⟨424437, 332⟩, ⟨425185, 371⟩, ⟨426001, 352⟩]
    (r:=496) (s:=⟨419706, 297⟩) (by decide) checkpoint496 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint512 : CheckpointAt (boundary 512) ⟨432326, 306⟩ :=
  verifyScoreRows_sound [⟨426760, 356⟩, ⟨427547, 370⟩, ⟨428334, 378⟩, ⟨429118, 366⟩, ⟨429910, 364⟩, ⟨430692, 350⟩, ⟨431501, 332⟩, ⟨432326, 306⟩]
    (r:=504) (s:=⟨426001, 352⟩) (by decide) checkpoint504 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint520 : CheckpointAt (boundary 520) ⟨438535, 313⟩ :=
  verifyScoreRows_sound [⟨433097, 316⟩, ⟨433895, 326⟩, ⟨434668, 335⟩, ⟨435443, 331⟩, ⟨436223, 340⟩, ⟨436982, 305⟩, ⟨437743, 298⟩, ⟨438535, 313⟩]
    (r:=512) (s:=⟨432326, 306⟩) (by decide) checkpoint512 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint528 : CheckpointAt (boundary 528) ⟨444786, 369⟩ :=
  verifyScoreRows_sound [⟨439307, 309⟩, ⟨440111, 329⟩, ⟨440861, 350⟩, ⟨441652, 344⟩, ⟨442434, 356⟩, ⟨443211, 370⟩, ⟨443986, 354⟩, ⟨444786, 369⟩]
    (r:=520) (s:=⟨438535, 313⟩) (by decide) checkpoint520 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint536 : CheckpointAt (boundary 536) ⟨451069, 322⟩ :=
  verifyScoreRows_sound [⟨445577, 355⟩, ⟨446355, 335⟩, ⟨447139, 340⟩, ⟨447924, 321⟩, ⟨448720, 323⟩, ⟨449494, 323⟩, ⟨450297, 307⟩, ⟨451069, 322⟩]
    (r:=528) (s:=⟨444786, 369⟩) (by decide) checkpoint528 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint544 : CheckpointAt (boundary 544) ⟨457299, 389⟩ :=
  verifyScoreRows_sound [⟨451868, 318⟩, ⟨452655, 332⟩, ⟨453415, 357⟩, ⟨454210, 388⟩, ⟨454954, 392⟩, ⟨455743, 401⟩, ⟨456518, 389⟩, ⟨457299, 389⟩]
    (r:=536) (s:=⟨451069, 322⟩) (by decide) checkpoint536 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint552 : CheckpointAt (boundary 552) ⟨463565, 360⟩ :=
  verifyScoreRows_sound [⟨458102, 387⟩, ⟨458892, 359⟩, ⟨459678, 363⟩, ⟨460455, 368⟩, ⟨461256, 353⟩, ⟨462031, 343⟩, ⟨462805, 370⟩, ⟨463565, 360⟩]
    (r:=544) (s:=⟨457299, 389⟩) (by decide) checkpoint544 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint560 : CheckpointAt (boundary 560) ⟨469882, 407⟩ :=
  verifyScoreRows_sound [⟨464357, 391⟩, ⟨465147, 403⟩, ⟨465924, 379⟩, ⟨466714, 403⟩, ⟨467504, 385⟩, ⟨468316, 373⟩, ⟨469088, 370⟩, ⟨469882, 407⟩]
    (r:=552) (s:=⟨463565, 360⟩) (by decide) checkpoint552 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint568 : CheckpointAt (boundary 568) ⟨476124, 361⟩ :=
  verifyScoreRows_sound [⟨470648, 407⟩, ⟨471427, 390⟩, ⟨472202, 395⟩, ⟨472999, 393⟩, ⟨473806, 376⟩, ⟨474578, 360⟩, ⟨475355, 345⟩, ⟨476124, 361⟩]
    (r:=560) (s:=⟨469882, 407⟩) (by decide) checkpoint560 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint576 : CheckpointAt (boundary 576) ⟨482403, 390⟩ :=
  verifyScoreRows_sound [⟨476911, 362⟩, ⟨477669, 360⟩, ⟨478480, 371⟩, ⟨479278, 379⟩, ⟨480068, 353⟩, ⟨480827, 352⟩, ⟨481615, 382⟩, ⟨482403, 390⟩]
    (r:=568) (s:=⟨476124, 361⟩) (by decide) checkpoint568 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint584 : CheckpointAt (boundary 584) ⟨488592, 495⟩ :=
  verifyScoreRows_sound [⟨483191, 392⟩, ⟨483976, 409⟩, ⟨484730, 411⟩, ⟨485480, 439⟩, ⟨486268, 439⟩, ⟨487040, 451⟩, ⟨487819, 468⟩, ⟨488592, 495⟩]
    (r:=576) (s:=⟨482403, 390⟩) (by decide) checkpoint576 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint592 : CheckpointAt (boundary 592) ⟨494815, 525⟩ :=
  verifyScoreRows_sound [⟨489376, 513⟩, ⟨490146, 534⟩, ⟨490926, 509⟩, ⟨491698, 503⟩, ⟨492487, 519⟩, ⟨493260, 517⟩, ⟨494050, 529⟩, ⟨494815, 525⟩]
    (r:=584) (s:=⟨488592, 495⟩) (by decide) checkpoint584 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint600 : CheckpointAt (boundary 600) ⟨501049, 500⟩ :=
  verifyScoreRows_sound [⟨495612, 538⟩, ⟨496377, 507⟩, ⟨497155, 499⟩, ⟨497938, 461⟩, ⟨498680, 508⟩, ⟨499468, 510⟩, ⟨500241, 523⟩, ⟨501049, 500⟩]
    (r:=592) (s:=⟨494815, 525⟩) (by decide) checkpoint592 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint608 : CheckpointAt (boundary 608) ⟨507232, 501⟩ :=
  verifyScoreRows_sound [⟨501799, 514⟩, ⟨502560, 514⟩, ⟨503345, 497⟩, ⟨504130, 481⟩, ⟨504916, 485⟩, ⟨505686, 512⟩, ⟨506438, 506⟩, ⟨507232, 501⟩]
    (r:=600) (s:=⟨501049, 500⟩) (by decide) checkpoint600 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint616 : CheckpointAt (boundary 616) ⟨513399, 542⟩ :=
  verifyScoreRows_sound [⟨507981, 519⟩, ⟨508760, 511⟩, ⟨509526, 497⟩, ⟨510299, 518⟩, ⟨511078, 524⟩, ⟨511873, 531⟩, ⟨512631, 526⟩, ⟨513399, 542⟩]
    (r:=608) (s:=⟨507232, 501⟩) (by decide) checkpoint608 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint624 : CheckpointAt (boundary 624) ⟨519627, 564⟩ :=
  verifyScoreRows_sound [⟨514179, 529⟩, ⟨514979, 540⟩, ⟨515748, 509⟩, ⟨516546, 526⟩, ⟨517295, 522⟩, ⟨518087, 526⟩, ⟨518854, 545⟩, ⟨519627, 564⟩]
    (r:=616) (s:=⟨513399, 542⟩) (by decide) checkpoint616 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint632 : CheckpointAt (boundary 632) ⟨525800, 574⟩ :=
  verifyScoreRows_sound [⟨520413, 596⟩, ⟨521192, 591⟩, ⟨521963, 589⟩, ⟨522741, 575⟩, ⟨523502, 589⟩, ⟨524269, 587⟩, ⟨525034, 569⟩, ⟨525800, 574⟩]
    (r:=624) (s:=⟨519627, 564⟩) (by decide) checkpoint624 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint640 : CheckpointAt (boundary 640) ⟨532018, 703⟩ :=
  verifyScoreRows_sound [⟨526559, 588⟩, ⟨527331, 590⟩, ⟨528136, 611⟩, ⟨528887, 614⟩, ⟨529673, 656⟩, ⟨530466, 699⟩, ⟨531251, 696⟩, ⟨532018, 703⟩]
    (r:=632) (s:=⟨525800, 574⟩) (by decide) checkpoint632 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint648 : CheckpointAt (boundary 648) ⟨538199, 717⟩ :=
  verifyScoreRows_sound [⟨532810, 725⟩, ⟨533570, 710⟩, ⟨534348, 699⟩, ⟨535111, 703⟩, ⟨535889, 706⟩, ⟨536668, 725⟩, ⟨537430, 721⟩, ⟨538199, 717⟩]
    (r:=640) (s:=⟨532018, 703⟩) (by decide) checkpoint640 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint656 : CheckpointAt (boundary 656) ⟨544386, 678⟩ :=
  verifyScoreRows_sound [⟨538992, 681⟩, ⟨539746, 693⟩, ⟨540516, 687⟩, ⟨541282, 669⟩, ⟨542036, 651⟩, ⟨542814, 652⟩, ⟨543604, 661⟩, ⟨544386, 678⟩]
    (r:=648) (s:=⟨538199, 717⟩) (by decide) checkpoint648 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint664 : CheckpointAt (boundary 664) ⟨550522, 686⟩ :=
  verifyScoreRows_sound [⟨545134, 678⟩, ⟨545883, 676⟩, ⟨546645, 670⟩, ⟨547430, 662⟩, ⟨548209, 672⟩, ⟨548953, 702⟩, ⟨549752, 694⟩, ⟨550522, 686⟩]
    (r:=656) (s:=⟨544386, 678⟩) (by decide) checkpoint656 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint672 : CheckpointAt (boundary 672) ⟨556704, 713⟩ :=
  verifyScoreRows_sound [⟨551311, 687⟩, ⟨552065, 700⟩, ⟨552857, 715⟩, ⟨553624, 730⟩, ⟨554402, 743⟩, ⟨555197, 730⟩, ⟨555941, 716⟩, ⟨556704, 713⟩]
    (r:=664) (s:=⟨550522, 686⟩) (by decide) checkpoint664 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint680 : CheckpointAt (boundary 680) ⟨562876, 726⟩ :=
  verifyScoreRows_sound [⟨557477, 708⟩, ⟨558249, 720⟩, ⟨559034, 724⟩, ⟨559798, 711⟩, ⟨560562, 733⟩, ⟨561347, 733⟩, ⟨562128, 723⟩, ⟨562876, 726⟩]
    (r:=672) (s:=⟨556704, 713⟩) (by decide) checkpoint672 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint688 : CheckpointAt (boundary 688) ⟨569008, 766⟩ :=
  verifyScoreRows_sound [⟨563652, 732⟩, ⟨564425, 748⟩, ⟨565184, 745⟩, ⟨565961, 746⟩, ⟨566715, 730⟩, ⟨567476, 757⟩, ⟨568233, 772⟩, ⟨569008, 766⟩]
    (r:=680) (s:=⟨562876, 726⟩) (by decide) checkpoint680 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint696 : CheckpointAt (boundary 696) ⟨575205, 795⟩ :=
  verifyScoreRows_sound [⟨569769, 780⟩, ⟨570555, 757⟩, ⟨571333, 750⟩, ⟨572102, 762⟩, ⟨572911, 761⟩, ⟨573668, 788⟩, ⟨574441, 787⟩, ⟨575205, 795⟩]
    (r:=688) (s:=⟨569008, 766⟩) (by decide) checkpoint688 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint704 : CheckpointAt (boundary 704) ⟨581422, 811⟩ :=
  verifyScoreRows_sound [⟨576008, 811⟩, ⟨576768, 841⟩, ⟨577540, 847⟩, ⟨578326, 869⟩, ⟨579094, 862⟩, ⟨579864, 827⟩, ⟨580619, 814⟩, ⟨581422, 811⟩]
    (r:=696) (s:=⟨575205, 795⟩) (by decide) checkpoint696 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint712 : CheckpointAt (boundary 712) ⟨587579, 760⟩ :=
  verifyScoreRows_sound [⟨582163, 810⟩, ⟨582936, 799⟩, ⟨583705, 812⟩, ⟨584484, 808⟩, ⟨585266, 813⟩, ⟨586029, 809⟩, ⟨586798, 775⟩, ⟨587579, 760⟩]
    (r:=704) (s:=⟨581422, 811⟩) (by decide) checkpoint704 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint720 : CheckpointAt (boundary 720) ⟨593691, 759⟩ :=
  verifyScoreRows_sound [⟨588359, 745⟩, ⟨589142, 740⟩, ⟨589895, 766⟩, ⟨590659, 764⟩, ⟨591403, 780⟩, ⟨592179, 776⟩, ⟨592936, 780⟩, ⟨593691, 759⟩]
    (r:=712) (s:=⟨587579, 760⟩) (by decide) checkpoint712 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint728 : CheckpointAt (boundary 728) ⟨599854, 728⟩ :=
  verifyScoreRows_sound [⟨594453, 763⟩, ⟨595225, 759⟩, ⟨596001, 771⟩, ⟨596754, 769⟩, ⟨597535, 741⟩, ⟨598313, 736⟩, ⟨599086, 734⟩, ⟨599854, 728⟩]
    (r:=720) (s:=⟨593691, 759⟩) (by decide) checkpoint720 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint736 : CheckpointAt (boundary 736) ⟨605930, 644⟩ :=
  verifyScoreRows_sound [⟨600596, 704⟩, ⟨601371, 693⟩, ⟨602154, 673⟩, ⟨602891, 670⟩, ⟨603643, 669⟩, ⟨604409, 669⟩, ⟨605169, 658⟩, ⟨605930, 644⟩]
    (r:=728) (s:=⟨599854, 728⟩) (by decide) checkpoint728 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint744 : CheckpointAt (boundary 744) ⟨612068, 662⟩ :=
  verifyScoreRows_sound [⟨606697, 651⟩, ⟨607458, 644⟩, ⟨608243, 651⟩, ⟨609020, 653⟩, ⟨609755, 652⟩, ⟨610513, 651⟩, ⟨611305, 648⟩, ⟨612068, 662⟩]
    (r:=736) (s:=⟨605930, 644⟩) (by decide) checkpoint736 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint752 : CheckpointAt (boundary 752) ⟨618247, 629⟩ :=
  verifyScoreRows_sound [⟨612834, 688⟩, ⟨613602, 672⟩, ⟨614373, 655⟩, ⟨615135, 653⟩, ⟨615910, 653⟩, ⟨616696, 633⟩, ⟨617463, 609⟩, ⟨618247, 629⟩]
    (r:=744) (s:=⟨612068, 662⟩) (by decide) checkpoint744 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint760 : CheckpointAt (boundary 760) ⟨624371, 664⟩ :=
  verifyScoreRows_sound [⟨618998, 619⟩, ⟨619766, 622⟩, ⟨620525, 630⟩, ⟨621307, 628⟩, ⟨622070, 632⟩, ⟨622828, 642⟩, ⟨623600, 651⟩, ⟨624371, 664⟩]
    (r:=752) (s:=⟨618247, 629⟩) (by decide) checkpoint752 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint768 : CheckpointAt (boundary 768) ⟨630460, 739⟩ :=
  verifyScoreRows_sound [⟨625140, 662⟩, ⟨625904, 649⟩, ⟨626658, 665⟩, ⟨627418, 706⟩, ⟨628178, 723⟩, ⟨628941, 716⟩, ⟨629686, 726⟩, ⟨630460, 739⟩]
    (r:=760) (s:=⟨624371, 664⟩) (by decide) checkpoint760 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint776 : CheckpointAt (boundary 776) ⟨636568, 741⟩ :=
  verifyScoreRows_sound [⟨631203, 727⟩, ⟨631980, 724⟩, ⟨632731, 726⟩, ⟨633495, 713⟩, ⟨634280, 726⟩, ⟨635037, 727⟩, ⟨635803, 748⟩, ⟨636568, 741⟩]
    (r:=768) (s:=⟨630460, 739⟩) (by decide) checkpoint768 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint784 : CheckpointAt (boundary 784) ⟨642700, 697⟩ :=
  verifyScoreRows_sound [⟨637337, 731⟩, ⟨638086, 745⟩, ⟨638885, 715⟩, ⟨639663, 707⟩, ⟨640409, 685⟩, ⟨641170, 690⟩, ⟨641939, 702⟩, ⟨642700, 697⟩]
    (r:=776) (s:=⟨636568, 741⟩) (by decide) checkpoint776 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint792 : CheckpointAt (boundary 792) ⟨648826, 741⟩ :=
  verifyScoreRows_sound [⟨643478, 691⟩, ⟨644251, 683⟩, ⟨645019, 693⟩, ⟨645766, 720⟩, ⟨646522, 702⟩, ⟨647263, 712⟩, ⟨648052, 720⟩, ⟨648826, 741⟩]
    (r:=784) (s:=⟨642700, 697⟩) (by decide) checkpoint784 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint800 : CheckpointAt (boundary 800) ⟨654910, 749⟩ :=
  verifyScoreRows_sound [⟨649574, 732⟩, ⟨650329, 737⟩, ⟨651087, 738⟩, ⟨651855, 739⟩, ⟨652640, 721⟩, ⟨653394, 716⟩, ⟨654169, 729⟩, ⟨654910, 749⟩]
    (r:=792) (s:=⟨648826, 741⟩) (by decide) checkpoint792 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint808 : CheckpointAt (boundary 808) ⟨660980, 759⟩ :=
  verifyScoreRows_sound [⟨655646, 753⟩, ⟨656431, 760⟩, ⟨657175, 753⟩, ⟨657936, 754⟩, ⟨658692, 753⟩, ⟨659449, 774⟩, ⟨660195, 763⟩, ⟨660980, 759⟩]
    (r:=800) (s:=⟨654910, 749⟩) (by decide) checkpoint800 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint816 : CheckpointAt (boundary 816) ⟨667035, 689⟩ :=
  verifyScoreRows_sound [⟨661725, 752⟩, ⟨662475, 738⟩, ⟨663238, 742⟩, ⟨663971, 734⟩, ⟨664729, 761⟩, ⟨665495, 748⟩, ⟨666269, 723⟩, ⟨667035, 689⟩]
    (r:=808) (s:=⟨660980, 759⟩) (by decide) checkpoint808 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint824 : CheckpointAt (boundary 824) ⟨673142, 676⟩ :=
  verifyScoreRows_sound [⟨667812, 715⟩, ⟨668583, 718⟩, ⟨669331, 698⟩, ⟨670103, 683⟩, ⟨670870, 678⟩, ⟨671620, 686⟩, ⟨672389, 682⟩, ⟨673142, 676⟩]
    (r:=816) (s:=⟨667035, 689⟩) (by decide) checkpoint816 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint832 : CheckpointAt (boundary 832) ⟨679213, 676⟩ :=
  verifyScoreRows_sound [⟨673920, 669⟩, ⟨674685, 668⟩, ⟨675423, 660⟩, ⟨676188, 664⟩, ⟨676915, 653⟩, ⟨677673, 659⟩, ⟨678427, 681⟩, ⟨679213, 676⟩]
    (r:=824) (s:=⟨673142, 676⟩) (by decide) checkpoint824 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint840 : CheckpointAt (boundary 840) ⟨685303, 700⟩ :=
  verifyScoreRows_sound [⟨679956, 686⟩, ⟨680724, 710⟩, ⟨681497, 690⟩, ⟨682260, 718⟩, ⟨683016, 721⟩, ⟨683766, 718⟩, ⟨684517, 709⟩, ⟨685303, 700⟩]
    (r:=832) (s:=⟨679213, 676⟩) (by decide) checkpoint832 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint848 : CheckpointAt (boundary 848) ⟨691415, 710⟩ :=
  verifyScoreRows_sound [⟨686042, 698⟩, ⟨686802, 684⟩, ⟨687583, 680⟩, ⟨688323, 687⟩, ⟨689103, 699⟩, ⟨689876, 696⟩, ⟨690645, 716⟩, ⟨691415, 710⟩]
    (r:=840) (s:=⟨685303, 700⟩) (by decide) checkpoint840 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint856 : CheckpointAt (boundary 856) ⟨697497, 770⟩ :=
  verifyScoreRows_sound [⟨692159, 716⟩, ⟨692928, 734⟩, ⟨693706, 733⟩, ⟨694451, 730⟩, ⟨695238, 749⟩, ⟨695994, 757⟩, ⟨696755, 764⟩, ⟨697497, 770⟩]
    (r:=848) (s:=⟨691415, 710⟩) (by decide) checkpoint848 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint864 : CheckpointAt (boundary 864) ⟨703584, 745⟩ :=
  verifyScoreRows_sound [⟨698253, 790⟩, ⟨699033, 775⟩, ⟨699809, 769⟩, ⟨700556, 780⟩, ⟨701304, 765⟩, ⟨702059, 759⟩, ⟨702825, 763⟩, ⟨703584, 745⟩]
    (r:=856) (s:=⟨697497, 770⟩) (by decide) checkpoint856 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint872 : CheckpointAt (boundary 872) ⟨709726, 737⟩ :=
  verifyScoreRows_sound [⟨704344, 762⟩, ⟨705108, 760⟩, ⟨705867, 760⟩, ⟨706660, 753⟩, ⟨707427, 731⟩, ⟨708187, 751⟩, ⟨708965, 746⟩, ⟨709726, 737⟩]
    (r:=864) (s:=⟨703584, 745⟩) (by decide) checkpoint864 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint880 : CheckpointAt (boundary 880) ⟨715729, 680⟩ :=
  verifyScoreRows_sound [⟨710472, 731⟩, ⟨711234, 733⟩, ⟨711975, 713⟩, ⟨712711, 712⟩, ⟨713463, 709⟩, ⟨714226, 704⟩, ⟨714997, 693⟩, ⟨715729, 680⟩]
    (r:=872) (s:=⟨709726, 737⟩) (by decide) checkpoint872 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint888 : CheckpointAt (boundary 888) ⟨721820, 706⟩ :=
  verifyScoreRows_sound [⟨716491, 675⟩, ⟨717283, 713⟩, ⟨718038, 729⟩, ⟨718786, 727⟩, ⟨719527, 715⟩, ⟨720306, 700⟩, ⟨721069, 703⟩, ⟨721820, 706⟩]
    (r:=880) (s:=⟨715729, 680⟩) (by decide) checkpoint880 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint896 : CheckpointAt (boundary 896) ⟨727876, 673⟩ :=
  verifyScoreRows_sound [⟨722580, 711⟩, ⟨723360, 702⟩, ⟨724116, 672⟩, ⟨724856, 708⟩, ⟨725637, 685⟩, ⟨726382, 684⟩, ⟨727127, 666⟩, ⟨727876, 673⟩]
    (r:=888) (s:=⟨721820, 706⟩) (by decide) checkpoint888 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint904 : CheckpointAt (boundary 904) ⟨733989, 713⟩ :=
  verifyScoreRows_sound [⟨728626, 669⟩, ⟨729394, 686⟩, ⟨730170, 683⟩, ⟨730919, 690⟩, ⟨731698, 695⟩, ⟨732458, 672⟩, ⟨733216, 677⟩, ⟨733989, 713⟩]
    (r:=896) (s:=⟨727876, 673⟩) (by decide) checkpoint896 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint912 : CheckpointAt (boundary 912) ⟨740030, 732⟩ :=
  verifyScoreRows_sound [⟨734707, 735⟩, ⟨735460, 739⟩, ⟨736234, 736⟩, ⟨736997, 719⟩, ⟨737767, 732⟩, ⟨738539, 732⟩, ⟨739283, 734⟩, ⟨740030, 732⟩]
    (r:=904) (s:=⟨733989, 713⟩) (by decide) checkpoint904 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint920 : CheckpointAt (boundary 920) ⟨746058, 761⟩ :=
  verifyScoreRows_sound [⟨740768, 752⟩, ⟨741534, 735⟩, ⟨742309, 718⟩, ⟨743055, 736⟩, ⟨743777, 755⟩, ⟨744559, 757⟩, ⟨745299, 742⟩, ⟨746058, 761⟩]
    (r:=912) (s:=⟨740030, 732⟩) (by decide) checkpoint912 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint928 : CheckpointAt (boundary 928) ⟨752070, 766⟩ :=
  verifyScoreRows_sound [⟨746827, 767⟩, ⟨747555, 787⟩, ⟨748328, 772⟩, ⟨749075, 779⟩, ⟨749816, 771⟩, ⟨750559, 747⟩, ⟨751332, 757⟩, ⟨752070, 766⟩]
    (r:=920) (s:=⟨746058, 761⟩) (by decide) checkpoint920 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint936 : CheckpointAt (boundary 936) ⟨758121, 791⟩ :=
  verifyScoreRows_sound [⟨752849, 759⟩, ⟨753582, 760⟩, ⟨754334, 772⟩, ⟨755119, 752⟩, ⟨755885, 757⟩, ⟨756626, 782⟩, ⟨757391, 780⟩, ⟨758121, 791⟩]
    (r:=928) (s:=⟨752070, 766⟩) (by decide) checkpoint928 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint944 : CheckpointAt (boundary 944) ⟨764239, 792⟩ :=
  verifyScoreRows_sound [⟨758891, 791⟩, ⟨759660, 816⟩, ⟨760434, 795⟩, ⟨761190, 788⟩, ⟨761939, 793⟩, ⟨762702, 800⟩, ⟨763448, 787⟩, ⟨764239, 792⟩]
    (r:=936) (s:=⟨758121, 791⟩) (by decide) checkpoint936 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint952 : CheckpointAt (boundary 952) ⟨770273, 776⟩ :=
  verifyScoreRows_sound [⟨765035, 793⟩, ⟨765748, 761⟩, ⟨766490, 783⟩, ⟨767278, 779⟩, ⟨768020, 770⟩, ⟨768752, 778⟩, ⟨769516, 785⟩, ⟨770273, 776⟩]
    (r:=944) (s:=⟨764239, 792⟩) (by decide) checkpoint944 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint960 : CheckpointAt (boundary 960) ⟨776329, 785⟩ :=
  verifyScoreRows_sound [⟨771027, 770⟩, ⟨771778, 773⟩, ⟨772529, 787⟩, ⟨773290, 804⟩, ⟨774029, 774⟩, ⟨774795, 762⟩, ⟨775548, 765⟩, ⟨776329, 785⟩]
    (r:=952) (s:=⟨770273, 776⟩) (by decide) checkpoint952 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint968 : CheckpointAt (boundary 968) ⟨782347, 833⟩ :=
  verifyScoreRows_sound [⟨777068, 778⟩, ⟨777823, 788⟩, ⟨778538, 805⟩, ⟨779300, 811⟩, ⟨780080, 809⟩, ⟨780839, 811⟩, ⟨781574, 803⟩, ⟨782347, 833⟩]
    (r:=960) (s:=⟨776329, 785⟩) (by decide) checkpoint960 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint976 : CheckpointAt (boundary 976) ⟨788377, 770⟩ :=
  verifyScoreRows_sound [⟨783097, 821⟩, ⟨783853, 804⟩, ⟨784612, 818⟩, ⟨785390, 812⟩, ⟨786140, 795⟩, ⟨786879, 796⟩, ⟨787642, 822⟩, ⟨788377, 770⟩]
    (r:=968) (s:=⟨782347, 833⟩) (by decide) checkpoint968 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint984 : CheckpointAt (boundary 984) ⟨794378, 715⟩ :=
  verifyScoreRows_sound [⟨789148, 757⟩, ⟨789885, 746⟩, ⟨790634, 723⟩, ⟨791386, 710⟩, ⟨792163, 690⟩, ⟨792905, 700⟩, ⟨793649, 713⟩, ⟨794378, 715⟩]
    (r:=976) (s:=⟨788377, 770⟩) (by decide) checkpoint976 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint992 : CheckpointAt (boundary 992) ⟨800400, 753⟩ :=
  verifyScoreRows_sound [⟨795152, 745⟩, ⟨795903, 766⟩, ⟨796654, 733⟩, ⟨797420, 724⟩, ⟨798158, 704⟩, ⟨798914, 738⟩, ⟨799657, 744⟩, ⟨800400, 753⟩]
    (r:=984) (s:=⟨794378, 715⟩) (by decide) checkpoint984 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1000 : CheckpointAt (boundary 1000) ⟨806455, 741⟩ :=
  verifyScoreRows_sound [⟨801171, 744⟩, ⟨801921, 731⟩, ⟨802684, 720⟩, ⟨803419, 705⟩, ⟨804171, 724⟩, ⟨804935, 712⟩, ⟨805679, 726⟩, ⟨806455, 741⟩]
    (r:=992) (s:=⟨800400, 753⟩) (by decide) checkpoint992 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1008 : CheckpointAt (boundary 1008) ⟨812512, 672⟩ :=
  verifyScoreRows_sound [⟨807239, 727⟩, ⟨807987, 700⟩, ⟨808715, 723⟩, ⟨809456, 718⟩, ⟨810213, 684⟩, ⟨811010, 693⟩, ⟨811761, 666⟩, ⟨812512, 672⟩]
    (r:=1000) (s:=⟨806455, 741⟩) (by decide) checkpoint1000 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1016 : CheckpointAt (boundary 1016) ⟨818514, 640⟩ :=
  verifyScoreRows_sound [⟨813278, 685⟩, ⟨814046, 699⟩, ⟨814785, 679⟩, ⟨815533, 683⟩, ⟨816287, 658⟩, ⟨817024, 647⟩, ⟨817804, 636⟩, ⟨818514, 640⟩]
    (r:=1008) (s:=⟨812512, 672⟩) (by decide) checkpoint1008 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1024 : CheckpointAt (boundary 1024) ⟨824508, 685⟩ :=
  verifyScoreRows_sound [⟨819251, 654⟩, ⟨820028, 680⟩, ⟨820782, 689⟩, ⟨821520, 688⟩, ⟨822263, 691⟩, ⟨823000, 687⟩, ⟨823749, 685⟩, ⟨824508, 685⟩]
    (r:=1016) (s:=⟨818514, 640⟩) (by decide) checkpoint1016 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1032 : CheckpointAt (boundary 1032) ⟨830531, 698⟩ :=
  verifyScoreRows_sound [⟨825276, 681⟩, ⟨826031, 688⟩, ⟨826787, 689⟩, ⟨827537, 671⟩, ⟨828275, 698⟩, ⟨829008, 702⟩, ⟨829785, 693⟩, ⟨830531, 698⟩]
    (r:=1024) (s:=⟨824508, 685⟩) (by decide) checkpoint1024 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1040 : CheckpointAt (boundary 1040) ⟨836584, 596⟩ :=
  verifyScoreRows_sound [⟨831276, 693⟩, ⟨832063, 689⟩, ⟨832798, 697⟩, ⟨833578, 677⟩, ⟨834320, 648⟩, ⟨835079, 640⟩, ⟨835854, 616⟩, ⟨836584, 596⟩]
    (r:=1032) (s:=⟨830531, 698⟩) (by decide) checkpoint1032 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1048 : CheckpointAt (boundary 1048) ⟨842595, 630⟩ :=
  verifyScoreRows_sound [⟨837339, 599⟩, ⟨838090, 575⟩, ⟨838844, 581⟩, ⟨839606, 592⟩, ⟨840357, 604⟩, ⟨841123, 606⟩, ⟨841863, 624⟩, ⟨842595, 630⟩]
    (r:=1040) (s:=⟨836584, 596⟩) (by decide) checkpoint1040 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1056 : CheckpointAt (boundary 1056) ⟨848508, 668⟩ :=
  verifyScoreRows_sound [⟨843330, 643⟩, ⟨844077, 633⟩, ⟨844809, 646⟩, ⟨845556, 656⟩, ⟨846300, 665⟩, ⟨847039, 685⟩, ⟨847798, 686⟩, ⟨848508, 668⟩]
    (r:=1048) (s:=⟨842595, 630⟩) (by decide) checkpoint1048 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1064 : CheckpointAt (boundary 1064) ⟨854496, 673⟩ :=
  verifyScoreRows_sound [⟨849294, 661⟩, ⟨850045, 675⟩, ⟨850803, 700⟩, ⟨851538, 691⟩, ⟨852283, 683⟩, ⟨853007, 684⟩, ⟨853752, 671⟩, ⟨854496, 673⟩]
    (r:=1056) (s:=⟨848508, 668⟩) (by decide) checkpoint1056 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1072 : CheckpointAt (boundary 1072) ⟨860465, 627⟩ :=
  verifyScoreRows_sound [⟨855227, 669⟩, ⟨855979, 642⟩, ⟨856716, 630⟩, ⟨857473, 636⟩, ⟨858224, 603⟩, ⟨858968, 605⟩, ⟨859708, 628⟩, ⟨860465, 627⟩]
    (r:=1064) (s:=⟨854496, 673⟩) (by decide) checkpoint1064 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1080 : CheckpointAt (boundary 1080) ⟨866470, 636⟩ :=
  verifyScoreRows_sound [⟨861230, 632⟩, ⟨861983, 634⟩, ⟨862737, 653⟩, ⟨863483, 623⟩, ⟨864223, 609⟩, ⟨864961, 619⟩, ⟨865711, 631⟩, ⟨866470, 636⟩]
    (r:=1072) (s:=⟨860465, 627⟩) (by decide) checkpoint1072 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1088 : CheckpointAt (boundary 1088) ⟨872474, 610⟩ :=
  verifyScoreRows_sound [⟨867190, 626⟩, ⟨867966, 634⟩, ⟨868735, 599⟩, ⟨869455, 620⟩, ⟨870221, 621⟩, ⟨870967, 607⟩, ⟨871734, 602⟩, ⟨872474, 610⟩]
    (r:=1080) (s:=⟨866470, 636⟩) (by decide) checkpoint1080 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1096 : CheckpointAt (boundary 1096) ⟨878415, 620⟩ :=
  verifyScoreRows_sound [⟨873217, 586⟩, ⟨873978, 601⟩, ⟨874707, 602⟩, ⟨875447, 619⟩, ⟨876199, 613⟩, ⟨876932, 623⟩, ⟨877667, 625⟩, ⟨878415, 620⟩]
    (r:=1088) (s:=⟨872474, 610⟩) (by decide) checkpoint1088 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1104 : CheckpointAt (boundary 1104) ⟨884377, 623⟩ :=
  verifyScoreRows_sound [⟨879163, 644⟩, ⟨879916, 647⟩, ⟨880641, 662⟩, ⟨881396, 675⟩, ⟨882146, 669⟩, ⟨882884, 639⟩, ⟨883619, 611⟩, ⟨884377, 623⟩]
    (r:=1096) (s:=⟨878415, 620⟩) (by decide) checkpoint1096 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1112 : CheckpointAt (boundary 1112) ⟨890420, 610⟩ :=
  verifyScoreRows_sound [⟨885140, 590⟩, ⟨885872, 569⟩, ⟨886658, 582⟩, ⟨887374, 584⟩, ⟨888139, 586⟩, ⟨888887, 580⟩, ⟨889642, 587⟩, ⟨890420, 610⟩]
    (r:=1104) (s:=⟨884377, 623⟩) (by decide) checkpoint1104 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1120 : CheckpointAt (boundary 1120) ⟨896371, 611⟩ :=
  verifyScoreRows_sound [⟨891169, 572⟩, ⟨891902, 582⟩, ⟨892650, 596⟩, ⟨893409, 611⟩, ⟨894148, 607⟩, ⟨894892, 639⟩, ⟨895637, 633⟩, ⟨896371, 611⟩]
    (r:=1112) (s:=⟨890420, 610⟩) (by decide) checkpoint1112 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1128 : CheckpointAt (boundary 1128) ⟨902396, 644⟩ :=
  verifyScoreRows_sound [⟨897147, 610⟩, ⟨897907, 637⟩, ⟨898651, 641⟩, ⟨899393, 645⟩, ⟨900127, 655⟩, ⟨900902, 652⟩, ⟨901651, 645⟩, ⟨902396, 644⟩]
    (r:=1120) (s:=⟨896371, 611⟩) (by decide) checkpoint1120 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1136 : CheckpointAt (boundary 1136) ⟨908372, 646⟩ :=
  verifyScoreRows_sound [⟨903153, 644⟩, ⟨903914, 649⟩, ⟨904678, 646⟩, ⟨905431, 637⟩, ⟨906174, 661⟩, ⟨906900, 659⟩, ⟨907633, 645⟩, ⟨908372, 646⟩]
    (r:=1128) (s:=⟨902396, 644⟩) (by decide) checkpoint1128 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1144 : CheckpointAt (boundary 1144) ⟨914286, 574⟩ :=
  verifyScoreRows_sound [⟨909111, 648⟩, ⟨909826, 649⟩, ⟨910567, 658⟩, ⟨911315, 626⟩, ⟨912088, 629⟩, ⟨912818, 592⟩, ⟨913537, 571⟩, ⟨914286, 574⟩]
    (r:=1136) (s:=⟨908372, 646⟩) (by decide) checkpoint1136 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1152 : CheckpointAt (boundary 1152) ⟨920293, 529⟩ :=
  verifyScoreRows_sound [⟨915056, 585⟩, ⟨915806, 602⟩, ⟨916543, 554⟩, ⟨917316, 551⟩, ⟨918056, 555⟩, ⟨918821, 536⟩, ⟨919552, 533⟩, ⟨920293, 529⟩]
    (r:=1144) (s:=⟨914286, 574⟩) (by decide) checkpoint1144 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1160 : CheckpointAt (boundary 1160) ⟨926242, 536⟩ :=
  verifyScoreRows_sound [⟨921036, 545⟩, ⟨921743, 509⟩, ⟨922480, 514⟩, ⟨923242, 520⟩, ⟨923969, 537⟩, ⟨924735, 526⟩, ⟨925476, 529⟩, ⟨926242, 536⟩]
    (r:=1152) (s:=⟨920293, 529⟩) (by decide) checkpoint1152 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1168 : CheckpointAt (boundary 1168) ⟨932263, 546⟩ :=
  verifyScoreRows_sound [⟨926996, 530⟩, ⟨927757, 552⟩, ⟨928481, 553⟩, ⟨929235, 532⟩, ⟨929976, 530⟩, ⟨930735, 541⟩, ⟨931494, 538⟩, ⟨932263, 546⟩]
    (r:=1160) (s:=⟨926242, 536⟩) (by decide) checkpoint1160 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1176 : CheckpointAt (boundary 1176) ⟨938242, 508⟩ :=
  verifyScoreRows_sound [⟨933004, 563⟩, ⟨933781, 575⟩, ⟨934528, 568⟩, ⟨935257, 584⟩, ⟨936008, 551⟩, ⟨936734, 543⟩, ⟨937485, 515⟩, ⟨938242, 508⟩]
    (r:=1168) (s:=⟨932263, 546⟩) (by decide) checkpoint1168 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1184 : CheckpointAt (boundary 1184) ⟨944176, 485⟩ :=
  verifyScoreRows_sound [⟨938955, 500⟩, ⟨939726, 498⟩, ⟨940447, 494⟩, ⟨941200, 498⟩, ⟨941926, 489⟩, ⟨942672, 471⟩, ⟨943417, 499⟩, ⟨944176, 485⟩]
    (r:=1176) (s:=⟨938242, 508⟩) (by decide) checkpoint1176 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1192 : CheckpointAt (boundary 1192) ⟨950089, 541⟩ :=
  verifyScoreRows_sound [⟨944925, 507⟩, ⟨945677, 507⟩, ⟨946444, 514⟩, ⟨947165, 514⟩, ⟨947884, 531⟩, ⟨948622, 547⟩, ⟨949354, 543⟩, ⟨950089, 541⟩]
    (r:=1184) (s:=⟨944176, 485⟩) (by decide) checkpoint1184 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1200 : CheckpointAt (boundary 1200) ⟨956081, 491⟩ :=
  verifyScoreRows_sound [⟨950842, 515⟩, ⟨951627, 515⟩, ⟨952364, 511⟩, ⟨953092, 481⟩, ⟨953854, 498⟩, ⟨954592, 491⟩, ⟨955331, 486⟩, ⟨956081, 491⟩]
    (r:=1192) (s:=⟨950089, 541⟩) (by decide) checkpoint1192 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1208 : CheckpointAt (boundary 1208) ⟨962063, 470⟩ :=
  verifyScoreRows_sound [⟨956841, 480⟩, ⟨957604, 474⟩, ⟨958331, 458⟩, ⟨959096, 466⟩, ⟨959824, 472⟩, ⟨960570, 485⟩, ⟨961332, 494⟩, ⟨962063, 470⟩]
    (r:=1200) (s:=⟨956081, 491⟩) (by decide) checkpoint1200 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1216 : CheckpointAt (boundary 1216) ⟨968003, 354⟩ :=
  verifyScoreRows_sound [⟨962798, 453⟩, ⟨963540, 418⟩, ⟨964274, 411⟩, ⟨965010, 371⟩, ⟨965740, 362⟩, ⟨966479, 340⟩, ⟨967230, 349⟩, ⟨968003, 354⟩]
    (r:=1208) (s:=⟨962063, 470⟩) (by decide) checkpoint1208 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1224 : CheckpointAt (boundary 1224) ⟨973911, 324⟩ :=
  verifyScoreRows_sound [⟨968702, 381⟩, ⟨969433, 373⟩, ⟨970174, 371⟩, ⟨970922, 357⟩, ⟨971653, 361⟩, ⟨972422, 342⟩, ⟨973167, 352⟩, ⟨973911, 324⟩]
    (r:=1216) (s:=⟨968003, 354⟩) (by decide) checkpoint1216 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1232 : CheckpointAt (boundary 1232) ⟨979826, 282⟩ :=
  verifyScoreRows_sound [⟨974647, 326⟩, ⟨975396, 317⟩, ⟨976130, 308⟩, ⟨976875, 306⟩, ⟨977610, 326⟩, ⟨978345, 298⟩, ⟨979097, 291⟩, ⟨979826, 282⟩]
    (r:=1224) (s:=⟨973911, 324⟩) (by decide) checkpoint1224 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1240 : CheckpointAt (boundary 1240) ⟨985775, 257⟩ :=
  verifyScoreRows_sound [⟨980580, 254⟩, ⟨981339, 223⟩, ⟨982055, 224⟩, ⟨982792, 213⟩, ⟨983516, 243⟩, ⟨984267, 268⟩, ⟨985021, 271⟩, ⟨985775, 257⟩]
    (r:=1232) (s:=⟨979826, 282⟩) (by decide) checkpoint1232 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1248 : CheckpointAt (boundary 1248) ⟨991736, 316⟩ :=
  verifyScoreRows_sound [⟨986515, 253⟩, ⟨987283, 228⟩, ⟨988020, 252⟩, ⟨988762, 285⟩, ⟨989507, 298⟩, ⟨990254, 307⟩, ⟨990983, 315⟩, ⟨991736, 316⟩]
    (r:=1240) (s:=⟨985775, 257⟩) (by decide) checkpoint1240 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1256 : CheckpointAt (boundary 1256) ⟨997597, 397⟩ :=
  verifyScoreRows_sound [⟨992488, 327⟩, ⟨993206, 320⟩, ⟨993929, 326⟩, ⟨994657, 335⟩, ⟨995381, 374⟩, ⟨996138, 393⟩, ⟨996861, 394⟩, ⟨997597, 397⟩]
    (r:=1248) (s:=⟨991736, 316⟩) (by decide) checkpoint1248 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem checkpoint1260 : CheckpointAt (boundary 1260) ⟨1000557, 372⟩ :=
  verifyScoreRows_sound [⟨998338, 368⟩, ⟨999072, 343⟩, ⟨999821, 338⟩, ⟨1000557, 372⟩]
    (r:=1256) (s:=⟨997597, 397⟩) (by decide) checkpoint1256 (by decide +kernel)

end OMA.PrimeGapBits

theorem OMA.solution : OMA.R_OeisA92243_conjecture2_R1.H1 :=
  OMA.PrimeGapBits.complete_floor OMA.PrimeGapBits.checkpoint1260 (by decide)
