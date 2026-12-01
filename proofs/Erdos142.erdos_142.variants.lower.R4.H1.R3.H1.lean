import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3
import Mathlib

/-!
# Step: a colouring of `{1, …, N}` with at most `4 N log N / r k N` colours and no monochromatic `k`-term progression

For `k ≥ 3` and `N ≥ 3` there are `q` and `c : ℕ → Fin q` with `q · r k N ≤ 4 N log N` such that every colour
class `{x ∈ {1, …, N} | c x = j}` is `k`-AP-free (`col_class`); the statement is this fact in the form asked for.

Proof. Take a `k`-AP-free `S ⊆ {1, …, N}` with `|S| = r k N ≥ 1` (`exists_card_eq_r`, `one_le_r`). The
covering lemma `cov_col` (greedy choice of translates in `ZMod N`: some translate of `S` covers at least the
share `|S| / N` of what is still uncovered, so `q ≤ 4 N log N / |S|` translates cover everything) gives
shifts `t : Fin q → ℕ` and a colouring `c` with `x + N = b + t (c x)` for some `b ∈ S`, for each
`x ∈ {1, …, N}`. A colour class is then a subset of a translate of `S`, and a translate of a `k`-AP-free set is
`k`-AP-free (`free_of_shift'`). A monochromatic progression `a, a + d, …, a + (k - 1) d` inside `{1, …, N}`
would lie in one class (`no_mono`).
-/

namespace E142Cov

open Finset

section Cyclic

variable {N : ℕ} [NeZero N]

/-- The points of `ZMod N` not covered by the translates `A + t i`. -/
def unc (A : Finset (ZMod N)) {q : ℕ} (t : Fin q → ZMod N) : Finset (ZMod N) :=
  univ.filter (fun x => ∀ i, x - t i ∉ A)

/-- Some translate `A + s` covers at least the share `|A| / N` of a set `U`. -/
lemma pigeon (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter (fun x => x - s ∈ A)).card := by
  have hsum : ∑ s : ZMod N, (U.filter (fun x => x - s ∈ A)).card = A.card * U.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← Finset.card_filter]
      have e : (univ.filter (fun s : ZMod N => x - s ∈ A)) = A.image (fun a => x - a) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          exact ⟨x - s, h, by ring⟩
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
      rw [e, Finset.card_image_of_injective _ sub_right_injective]
    rw [Finset.sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 : ∑ s : ZMod N, N * (U.filter (fun x => x - s ∈ A)).card <
      ∑ _s : ZMod N, A.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  rw [← Finset.mul_sum, hsum] at h2
  simp [ZMod.card] at h2

/-- Greedy covering: `q` translates of `A` leave at most `N (1 - |A|/N)^q` points uncovered. -/
lemma greedy (A : Finset (ZMod N)) : ∀ q : ℕ, ∃ t : Fin q → ZMod N,
    ((unc A t).card : ℝ) ≤ N * (1 - (A.card : ℝ) / N) ^ q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have h0 : 0 ≤ 1 - (A.card : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  intro q
  induction q with
  | zero =>
    refine ⟨fun i => i.elim0, ?_⟩
    rw [pow_zero, mul_one]
    have h := Finset.card_le_univ (unc A (fun i : Fin 0 => i.elim0))
    rw [ZMod.card] at h
    exact_mod_cast h
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pigeon A (unc A t)
    refine ⟨Fin.cons s t, ?_⟩
    have hU : unc A (Fin.cons s t : Fin (q + 1) → ZMod N) =
        (unc A t).filter (fun x => ¬ x - s ∈ A) := by
      ext x
      simp only [unc, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (s := unc A t) (fun x => x - s ∈ A)
    rw [hU]
    have hs' : (A.card : ℝ) * (unc A t).card ≤
        N * ((unc A t).filter (fun x => x - s ∈ A)).card := by exact_mod_cast hs
    have hsp : (((unc A t).filter (fun x => x - s ∈ A)).card : ℝ) +
        ((unc A t).filter (fun x => ¬ x - s ∈ A)).card = (unc A t).card := by
      exact_mod_cast hsplit
    have h1 : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card ≤
        (N - A.card) * (unc A t).card := by
      have e : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          N * (unc A t).card - N * ((unc A t).filter (fun x => x - s ∈ A)).card := by
        rw [← hsp]
        ring
      rw [e]
      linarith
    have h2 : (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ) ≤
        (1 - (A.card : ℝ) / N) * (unc A t).card := by
      rw [← sub_nonneg]
      have e : (1 - (A.card : ℝ) / N) * (unc A t).card -
          ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          ((N - A.card) * (unc A t).card -
            N * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card) / N := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) hN.le
    calc (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / N) * (unc A t).card := h2
      _ ≤ (1 - (A.card : ℝ) / N) * (N * (1 - (A.card : ℝ) / N) ^ q) :=
          mul_le_mul_of_nonneg_left ht h0
      _ = N * (1 - (A.card : ℝ) / N) ^ (q + 1) := by ring

end Cyclic

/-- Residues: the cast `ℕ → ZMod N` is injective on `{1, …, N}`. -/
lemma cast_injOn (N : ℕ) : Set.InjOn (fun a : ℕ => (a : ZMod N)) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_Icc.1 (Finset.mem_coe.1 hb)
  have hmod : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).1 hab
  rcases le_total a b with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- `(1 - m/N)^q ≤ 1/2` when `N ≤ q m` and `m ≤ N`. -/
lemma decay {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N ≤ q * m) :
    (1 - m / N) ^ q ≤ 1 / 2 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) ≤ -1 := by
    have h : 1 ≤ q * m / N := by
      rw [le_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) ≤ Real.exp (-1) := Real.exp_le_exp.2 h3
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    have hp := Real.exp_pos (-1)
    have he : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      simp
    have h2' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

/-- `q` translates of `A ⊆ {1, …, N}` by amounts in `[0, N]` cover at least `N / 4` integers when `N ≤ q |A|`. -/
theorem cover : ∀ (N q : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
    ∃ t : Fin q → ℕ, (∀ i, t i ≤ N) ∧
      N ≤ 4 * (Finset.univ.biUnion (fun i => A.map (addLeftEmbedding (t i)))).card := by
  intro N q A hN hA hq
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod N), A' = A.image (fun a : ℕ => (a : ZMod N)) := ⟨_, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  obtain ⟨t', ht'⟩ := greedy A' q
  refine ⟨fun i => (t' i).val, fun i => (ZMod.val_lt (t' i)).le, ?_⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ,
      V = Finset.univ.biUnion (fun i => A.map (addLeftEmbedding ((t' i).val))) := ⟨_, rfl⟩
  rw [← hV]
  have hsub : (Finset.univ : Finset (ZMod N)) ⊆ unc A' t' ∪ V.image (fun v : ℕ => (v : ZMod N)) := by
    intro x _
    by_cases hx : x ∈ unc A' t'
    · exact Finset.mem_union_left _ hx
    · refine Finset.mem_union_right _ ?_
      simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hx
      obtain ⟨i, hi⟩ := hx
      rw [hA'] at hi
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hi
      refine Finset.mem_image.2 ⟨(t' i).val + a, ?_, ?_⟩
      · rw [hV]
        simp only [mem_biUnion, mem_univ, true_and, mem_map, addLeftEmbedding_apply]
        exact ⟨i, a, ha, rfl⟩
      · push_cast
        rw [ZMod.natCast_zmod_val, hax]
        ring
  have h1 : N ≤ (unc A' t').card + V.card := by
    calc N = (Finset.univ : Finset (ZMod N)).card := by rw [Finset.card_univ, ZMod.card]
      _ ≤ (unc A' t' ∪ V.image (fun v : ℕ => (v : ZMod N))).card := Finset.card_le_card hsub
      _ ≤ (unc A' t').card + (V.image (fun v : ℕ => (v : ZMod N))).card := Finset.card_union_le _ _
      _ ≤ (unc A' t').card + V.card := Nat.add_le_add_left Finset.card_image_le _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmr : (A'.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A'
    rw [ZMod.card] at h
    exact_mod_cast h
  have hqr : (N : ℝ) ≤ q * (A'.card : ℝ) := by
    rw [hcardA]
    exact_mod_cast hq
  have hd := decay q hNr hmr hqr
  have h2 : ((unc A' t').card : ℝ) ≤ N * (1 / 2) :=
    le_trans ht' (mul_le_mul_of_nonneg_left hd hNr.le)
  have h3 : 2 * (unc A' t').card ≤ N := by
    have : (2 : ℝ) * (unc A' t').card ≤ N := by linarith
    exact_mod_cast this
  omega


/-- With `q m > N log N` the greedy bound is below one. -/
lemma decay_lt {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N * Real.log N < q * m) :
    N * (1 - m / N) ^ q < 1 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) < -Real.log N := by
    have h : Real.log N < q * m / N := by
      rw [lt_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) < Real.exp (-Real.log N) := Real.exp_lt_exp.2 h3
  have h5 : Real.exp (-Real.log N) = N⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have h6 : (1 - m / N) ^ q < N⁻¹ := by
    rw [← h5]
    exact lt_of_le_of_lt (h1.trans_eq h2) h4
  calc N * (1 - m / N) ^ q < N * N⁻¹ := mul_lt_mul_of_pos_left h6 hN
    _ = 1 := mul_inv_cancel₀ hN.ne'


/-- A number `q₀` of cyclic translates that suffices: `N log N < q₀ |A| ≤ N log N + |A|`. -/
lemma q0_spec (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hne : A.Nonempty) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ (N : ℝ) * Real.log N < q₀ * A.card ∧
      (q₀ : ℝ) * A.card ≤ N * Real.log N + A.card := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hx0 : 0 ≤ (N : ℝ) * Real.log N / A.card :=
    div_nonneg (mul_nonneg (by linarith) hL) (by linarith)
  have e : ((N : ℝ) * Real.log N / A.card) * A.card = N * Real.log N := by
    field_simp
  refine ⟨⌊(N : ℝ) * Real.log N / A.card⌋₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one ((N : ℝ) * Real.log N / A.card)
    have h' := (div_lt_iff₀ (by linarith : (0 : ℝ) < A.card)).1 h
    push_cast
    exact h'
  · have h := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) (by linarith : (0 : ℝ) ≤ A.card)
    push_cast
    linarith

/-- Normal form of a full cover: if `N log N < q₀ |A|` there are shifts `τ c < N` such that every
`x ∈ [1, N]` is `y + τ (j / 2)` (`j` even) or `y + τ (j / 2) - N` (`j` odd) for some `j < 2 q₀`, `y ∈ A`. -/
theorem nf1 (N : ℕ) (A : Finset ℕ) (q₀ : ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N)
    (hq : (N : ℝ) * Real.log N < q₀ * A.card) :
    ∃ τ : ℕ → ℕ, (∀ c, τ c < N) ∧ ∀ x ∈ Finset.Icc 1 N, ∃ j, j < 2 * q₀ ∧ ∃ y ∈ A,
      (j % 2 = 0 ∧ x = y + τ (j / 2)) ∨ (j % 2 = 1 ∧ x + N = y + τ (j / 2)) := by
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod N), A' = A.image (fun a : ℕ => (a : ZMod N)) := ⟨_, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  have hmN : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : A.card ≤ N)
  obtain ⟨t', ht'⟩ := greedy A' q₀
  have hempty : unc A' t' = ∅ := by
    have hd := decay_lt (N := (N : ℝ)) (m := (A'.card : ℝ)) q₀ hNr
      (by rw [hcardA]; exact hmN) (by rw [hcardA]; exact hq)
    have hlt : ((unc A' t').card : ℝ) < 1 := lt_of_le_of_lt ht' hd
    have h0 : (unc A' t').card = 0 := by
      have h : (unc A' t').card < 1 := by exact_mod_cast hlt
      omega
    exact Finset.card_eq_zero.1 h0
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℕ, ∀ c, τ c = if h : c < q₀ then (t' ⟨c, h⟩).val else 0 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨τ, fun c => ?_, ?_⟩
  · rw [hτdef]
    by_cases h : c < q₀
    · rw [dif_pos h]
      exact ZMod.val_lt _
    · rw [dif_neg h]
      exact hN
  · intro x hx
    have hxu : (x : ZMod N) ∉ unc A' t' := by simp [hempty]
    simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
    obtain ⟨i, hi⟩ := hxu
    rw [hA'] at hi
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hi
    have hx' := Finset.mem_Icc.1 hx
    have ha' := Finset.mem_Icc.1 (hA ha)
    have hτ := ZMod.val_lt (t' i)
    have hcast : ((a + (t' i).val : ℕ) : ZMod N) = (x : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, hax]
      ring
    have hmod : a + (t' i).val ≡ x [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ N).1 hcast
    have hi2 := i.isLt
    have hval : τ i.val = (t' i).val := by
      rw [hτdef, dif_pos i.isLt]
    have e0 : 2 * i.val / 2 = i.val := by omega
    have e1 : (2 * i.val + 1) / 2 = i.val := by omega
    rcases Nat.lt_or_ge (a + (t' i).val) x with hlt | hge
    · exfalso
      have hd := (Nat.modEq_iff_dvd' hlt.le).1 hmod
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd := (Nat.modEq_iff_dvd' hge).1 hmod.symm
      obtain ⟨k, hk⟩ := hd
      have hk2 : k < 2 := by
        by_contra hk2
        have h2 : 2 ≤ k := by omega
        have h3 : N * 2 ≤ N * k := Nat.mul_le_mul_left N h2
        omega
      interval_cases k
      · refine ⟨2 * i.val, by omega, a, ha, Or.inl ⟨by omega, ?_⟩⟩
        rw [e0, hval]
        omega
      · refine ⟨2 * i.val + 1, by omega, a, ha, Or.inr ⟨by omega, ?_⟩⟩
        rw [e1, hval]
        omega

lemma card_le_N {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) : (A.card : ℝ) ≤ N := by
  have h := Finset.card_le_card hA
  rw [Nat.card_Icc] at h
  exact_mod_cast (by omega : A.card ≤ N)

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `4 N log N / |A|` shifts `t j` with `x + N = b + t j`, for `N ≥ 3`. -/
theorem cov_i : ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q,
        ∃ b ∈ A, x + N = b + t j := by
  intro N hN A hA hne
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A (by omega) hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ (by omega) hA hq1
  have hL := one_le_log hN
  have hmN := card_le_N hA
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hL hNr
  refine ⟨2 * q₀, by omega, ?_,
    fun j => if j.val % 2 = 0 then τ (j.val / 2) + N else τ (j.val / 2), ?_⟩
  · push_cast
    linarith
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov x hx
    refine ⟨⟨j, hj⟩, y, hy, ?_⟩
    show x + N = y + (if j % 2 = 0 then τ (j / 2) + N else τ (j / 2))
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [if_pos h0]
      omega
    · rw [if_neg (by omega)]
      omega

/-- A colouring form: `q` shifts with `2 N (1 + log N) ≤ q |A|`. -/
theorem cov_ii : ∀ N q : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ (q : ℝ) * A.card →
    ∃ (c : ℕ → Fin q) (s : Fin q → ℕ), ∀ x ∈ Finset.Icc 1 N,
      ∃ y ∈ A, y + N = x + s (c x) := by
  intro N q hN A hA hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hmN := card_le_N hA
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hNL : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg (by linarith) hL
  have h2 : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by
    have : q ≤ 2 * (q / 2) + 1 := by omega
    exact_mod_cast this
  have h2' := mul_le_mul_of_nonneg_right h2 hm0
  have hq1 : (N : ℝ) * Real.log N < ((q / 2 : ℕ) : ℝ) * A.card := by
    nlinarith
  have hqpos : 0 < q := by
    by_contra h
    have h0 : q = 0 := by omega
    rw [h0] at hq1
    norm_num at hq1
    linarith
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A (q / 2) hN hA hq1
  choose! jf hjf using hcov
  refine ⟨fun x => ⟨jf x % q, Nat.mod_lt _ hqpos⟩,
    fun j => if j.val % 2 = 0 then N - τ (j.val / 2) else 2 * N - τ (j.val / 2), ?_⟩
  intro x hx
  obtain ⟨hj, y, hy, h⟩ := hjf x hx
  have hjq : jf x % q = jf x := Nat.mod_eq_of_lt (by omega)
  have hτj := hτ (jf x / 2)
  refine ⟨y, hy, ?_⟩
  show y + N = x + (if (jf x % q) % 2 = 0 then N - τ ((jf x % q) / 2)
    else 2 * N - τ ((jf x % q) / 2))
  rw [hjq]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [if_pos h0]
    omega
  · rw [if_neg (by omega)]
    omega

/-- `4 N (1 + log N) / |A|` shifts with `x + shift j = N + b` for `x < N`, every `N`. -/
theorem cov_iii : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) * A.card ≤ 4 * N * (1 + Real.log (N : ℝ)) ∧
      ∃ shift : Fin m → ℕ, ∀ x < N, ∃ j : Fin m, ∃ b ∈ A, x + shift j = N + b := by
  intro N A hA hne
  have hN : 0 < N := by
    obtain ⟨a, ha⟩ := hne
    have := Finset.mem_Icc.1 (hA ha)
    omega
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A hN hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ hN hA hq1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hmN := card_le_N hA
  have hNL : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg (by linarith) hL
  refine ⟨2 * q₀, by omega, ?_,
    fun j => if j.val % 2 = 0 then N + 1 - τ (j.val / 2) else 2 * N + 1 - τ (j.val / 2), ?_⟩
  · push_cast
    linarith
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov (x + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hτj := hτ (j / 2)
    refine ⟨⟨j, hj⟩, y, hy, ?_⟩
    show x + (if j % 2 = 0 then N + 1 - τ (j / 2) else 2 * N + 1 - τ (j / 2)) = N + y
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [if_pos h0]
      omega
    · rw [if_neg (by omega)]
      omega

/-- A set `T` of at most `4 N log N / |A|` integer shifts with `x + t ∈ A`, for `N ≥ 3`. -/
theorem cov_iv : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ T : Finset ℤ, (T.card : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, (x : ℤ) + t = y := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A (by omega) hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ (by omega) hA hq1
  have hL := one_le_log hN
  have hmN := card_le_N hA
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hL hNr
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = (Finset.range (2 * q₀)).image
      (fun j => if j % 2 = 0 then -(τ (j / 2) : ℤ) else (N : ℤ) - τ (j / 2)) := ⟨_, rfl⟩
  refine ⟨T, ?_, ?_⟩
  · have hc : T.card ≤ 2 * q₀ := by
      rw [hT]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have hc' : (T.card : ℝ) ≤ 2 * q₀ := by exact_mod_cast hc
    have h4 := mul_le_mul_of_nonneg_right hc' hm0
    linarith
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov x hx
    refine ⟨if j % 2 = 0 then -(τ (j / 2) : ℤ) else (N : ℤ) - τ (j / 2), ?_, y, hy, ?_⟩
    · rw [hT]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [if_pos h0]
        omega
      · rw [if_neg (by omega)]
        omega

/-- One translate: some `t` leaves at most the share `1 - |E| / p` of `U` outside `E - t`. -/
theorem cov_v : ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ T : Finset ℕ, (T.card : ℝ) * S.card ≤ 4 * N * (1 + Real.log (N : ℝ)) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ S, N + x = y + t := by
  intro N hN A hA hne
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A hN hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ hN hA hq1
  have hmN := card_le_N hA
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hlog : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hNl := mul_nonneg hNr hlog
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range (2 * q₀)).image
      (fun j => if j % 2 = 0 then N + τ (j / 2) else τ (j / 2)) := ⟨_, rfl⟩
  refine ⟨T, ?_, ?_⟩
  · have hc : T.card ≤ 2 * q₀ := by
      rw [hT]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have hc' : (T.card : ℝ) ≤ 2 * q₀ := by exact_mod_cast hc
    have h4 := mul_le_mul_of_nonneg_right hc' hm0
    linarith
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov x hx
    refine ⟨if j % 2 = 0 then N + τ (j / 2) else τ (j / 2), ?_, y, hy, ?_⟩
    · rw [hT]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [if_pos h0]
        omega
      · rw [if_neg (by omega)]
        omega

theorem cov_z : ∀ (P r : ℕ) [Fact P.Prime] (A : Finset (ZMod P)),
    (P : ℝ) * Real.log P < (r : ℝ) * A.card → ∃ s : Fin r → ZMod P, ∀ x : ZMod P, ∃ j, x + s j ∈ A := by
  intro P r hP A hlt
  have hPpos : 0 < P := hP.out.pos
  have : NeZero P := ⟨by omega⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hmP : (A.card : ℝ) ≤ P := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  obtain ⟨t, ht⟩ := greedy A r
  have hempty : unc A t = ∅ := by
    have hd := decay_lt (N := (P : ℝ)) (m := (A.card : ℝ)) r hPr hmP hlt
    have hlt' : ((unc A t).card : ℝ) < 1 := lt_of_le_of_lt ht hd
    have h0 : (unc A t).card = 0 := by
      have h : (unc A t).card < 1 := by exact_mod_cast hlt'
      omega
    exact Finset.card_eq_zero.1 h0
  refine ⟨fun j => -t j, fun x => ?_⟩
  have hxu : x ∉ unc A t := by simp [hempty]
  simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
  obtain ⟨i, hi⟩ := hxu
  exact ⟨i, by rw [← sub_eq_add_neg]; exact hi⟩

theorem cov_vi : ∀ j t : ℕ, 1 ≤ j → 1 ≤ t → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    8 * j * 4 ^ j ≤ t * S.card →
    ∃ f : ℕ → Fin t, ∀ c : Fin t, ∃ u v : ℕ, ∀ x ∈ Finset.Icc 1 (4 ^ j), f x = c →
      ∃ y ∈ S, x + u = y + v := by
  intro j t hj ht S hS hbig
  have hNpos : 0 < 4 ^ j := by positivity
  have e : ((4 ^ j : ℕ) : ℝ) = (4 : ℝ) ^ j := by norm_num
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hlog : Real.log ((4 : ℝ) ^ j) ≤ 2 * j := by
    rw [Real.log_pow]
    have h4 : Real.log 4 ≤ 2 := by
      have h := Real.log_two_lt_d9
      have e4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [e4]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hj0]
  have hreal : 2 * ((4 ^ j : ℕ) : ℝ) * (1 + Real.log ((4 ^ j : ℕ) : ℝ)) ≤ (t : ℝ) * S.card := by
    have h1 : ((8 * j * 4 ^ j : ℕ) : ℝ) ≤ ((t * S.card : ℕ) : ℝ) := by exact_mod_cast hbig
    rw [e]
    push_cast at h1
    nlinarith [mul_nonneg h4pos.le (sub_nonneg.2 hlog), mul_nonneg h4pos.le (sub_nonneg.2 hjr),
      mul_nonneg h4pos.le hj0]
  obtain ⟨c, s, hcs⟩ := cov_ii (4 ^ j) t hNpos S hS hreal
  refine ⟨c, fun γ => ⟨s γ, 4 ^ j, fun x hx hxc => ?_⟩⟩
  obtain ⟨y, hy, hyx⟩ := hcs x hx
  refine ⟨y, hy, ?_⟩
  rw [hxc] at hyx
  omega

theorem cov_vii : ∀ (N : ℕ) (R : Finset ℕ), R ⊆ Finset.Icc 1 N → R.Nonempty →
    ∃ S : Finset ℤ, S.card * R.card ≤ 4 * N * (Nat.log 2 N + 1) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, ∃ y ∈ R, (y : ℤ) = x + s := by
  intro N A hA hne
  have hN : 0 < N := by
    obtain ⟨a, ha⟩ := hne
    have := Finset.mem_Icc.1 (hA ha)
    omega
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A hN hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ hN hA hq1
  have hmN := card_le_N hA
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : Real.log (N : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N).le
    have h2 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) := Real.log_le_log hNr h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h4 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = (Finset.range (2 * q₀)).image
      (fun j => if j % 2 = 0 then -(τ (j / 2) : ℤ) else (N : ℤ) - τ (j / 2)) := ⟨_, rfl⟩
  refine ⟨T, ?_, ?_⟩
  · have hc : T.card ≤ 2 * q₀ := by
      rw [hT]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have hc' : (T.card : ℝ) ≤ 2 * q₀ := by exact_mod_cast hc
    have h4 := mul_le_mul_of_nonneg_right hc' hm0
    have h5 := mul_le_mul_of_nonneg_left hlogN hNr.le
    have h6 : (0 : ℝ) ≤ (N : ℝ) * (Nat.log 2 N : ℝ) := mul_nonneg hNr.le (Nat.cast_nonneg _)
    have hreal : ((T.card * A.card : ℕ) : ℝ) ≤ ((4 * N * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      push_cast
      push_cast at h5
      nlinarith
    exact_mod_cast hreal
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov x hx
    refine ⟨if j % 2 = 0 then -(τ (j / 2) : ℤ) else (N : ℤ) - τ (j / 2), ?_, y, hy, ?_⟩
    · rw [hT]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [if_pos h0]
        omega
      · rw [if_neg (by omega)]
        omega

/-- Windows: a set `T ⊆ (t, t + L]` with `L < (log L)^2 |T|` covers `t + {1, …, L}` shifted by `L` with at most
`(log L)^4` shifts, for large `L`. From `cov_ii` with `q = ⌊(log L)^4⌋`. -/
theorem cov_viii : ∀ᶠ L : ℕ in Filter.atTop, ∀ (t : ℕ) (T : Finset ℕ), T ⊆ Finset.Ioc t (t + L) →
    (L : ℝ) < Real.log (L : ℝ) ^ (2 : ℕ) * T.card →
    ∃ (r : ℕ) (s : Fin r → ℕ), (r : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) ∧
      ∀ x ∈ Finset.Icc 1 L, ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + s j := by
  have hlog : ∀ᶠ L : ℕ in Filter.atTop, (3 : ℝ) ≤ Real.log (L : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with L hl hL1 t T hT hTL
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = T.image (fun y => y - t) := ⟨_, rfl⟩
  have hA : A ⊆ Finset.Icc 1 L := by
    intro a ha
    rw [hAdef] at ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    have := Finset.mem_Ioc.1 (hT hy)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard : A.card = T.card := by
    rw [hAdef]
    apply Finset.card_image_of_injOn
    intro y hy z hz hyz
    have h1 := Finset.mem_Ioc.1 (hT hy)
    have h2 := Finset.mem_Ioc.1 (hT hz)
    simp only at hyz
    omega
  have hmL : (T.card : ℝ) ≤ L := by
    rw [← hcard]
    exact card_le_N hA
  have hm0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) := by positivity
  have hq1 : Real.log (L : ℝ) ^ (4 : ℕ) - 1 < (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (L : ℝ) ^ (4 : ℕ))
    linarith
  have hq2 : (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) := Nat.floor_le hq0
  have hkey : 2 * (L : ℝ) * (1 + Real.log (L : ℝ)) ≤
      (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) * A.card := by
    rw [hcard]
    have h1 : (Real.log (L : ℝ) ^ (4 : ℕ) - 1) * (T.card : ℝ) ≤
        (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) * T.card := mul_le_mul_of_nonneg_right hq1.le hm0
    have h2 : (L : ℝ) * (Real.log (L : ℝ) ^ (2 : ℕ) - 1) ≤
        (Real.log (L : ℝ) ^ (4 : ℕ) - 1) * (T.card : ℝ) := by
      nlinarith [mul_nonneg (sq_nonneg (Real.log (L : ℝ))) (sub_nonneg.2 hTL.le)]
    have h3 : 2 * (L : ℝ) * (1 + Real.log (L : ℝ)) ≤ L * (Real.log (L : ℝ) ^ (2 : ℕ) - 1) := by
      nlinarith [mul_nonneg hLr (mul_nonneg (sub_nonneg.2 hl)
        (by linarith : (0 : ℝ) ≤ Real.log (L : ℝ) + 1))]
    linarith
  obtain ⟨c, s, hcs⟩ := cov_ii L _ (by omega) A hA hkey
  refine ⟨_, s, hq2, fun x hx => ?_⟩
  obtain ⟨a, ha, hax⟩ := hcs x hx
  rw [hAdef] at ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
  have h1 := Finset.mem_Ioc.1 (hT hy)
  exact ⟨c x, y, hy, by omega⟩

theorem pig : ∀ p : ℕ, 0 < p → ∀ E U : Finset (ZMod p), ∃ t : ZMod p,
    ((U.filter (fun x => x + t ∉ E)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (E.card : ℝ) / p) := by
  intro p hp E U
  have : NeZero p := ⟨by omega⟩
  obtain ⟨s, hs⟩ := pigeon E U
  refine ⟨-s, ?_⟩
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => x + -s ∈ E)
  have heq : U.filter (fun x => x + -s ∈ E) = U.filter (fun x => x - s ∈ E) := by
    refine Finset.filter_congr (fun x _ => ?_)
    rw [sub_eq_add_neg]
  rw [heq] at hsplit
  have hs' : (E.card : ℝ) * U.card ≤ p * ((U.filter (fun x => x - s ∈ E)).card : ℝ) := by
    exact_mod_cast hs
  have hsp : ((U.filter (fun x => x - s ∈ E)).card : ℝ) +
      ((U.filter (fun x => ¬ (x + -s ∈ E))).card : ℝ) = U.card := by exact_mod_cast hsplit
  have h3 : (p : ℝ) * (((U.filter (fun x => x - s ∈ E)).card : ℝ) +
      ((U.filter (fun x => ¬ (x + -s ∈ E))).card : ℝ)) = p * U.card := by rw [hsp]
  have e : (U.card : ℝ) * (1 - (E.card : ℝ) / p) = (p * U.card - E.card * U.card) / p := by
    field_simp
  rw [e, le_div_iff₀ hpr]
  nlinarith

/-- Covering of `ZMod N` by `q` translates of `E` when `N log N < q |E|` (any modulus `N > 0`). -/
theorem cov_zn : ∀ (N q : ℕ), 0 < N → 0 < q → ∀ E : Finset (ZMod N),
    (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * E.card →
    ∃ t : Fin q → ZMod N, ∀ x : ZMod N, ∃ j, x - t j ∈ E := by
  intro N q hN _ E hlt
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmN : (E.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ E
    rw [ZMod.card] at h
    exact_mod_cast h
  obtain ⟨t, ht⟩ := greedy E q
  have hempty : unc E t = ∅ := by
    have hd := decay_lt (N := (N : ℝ)) (m := (E.card : ℝ)) q hNr hmN hlt
    have hlt' : ((unc E t).card : ℝ) < 1 := lt_of_le_of_lt ht hd
    have h0 : (unc E t).card = 0 := by
      have h : (unc E t).card < 1 := by exact_mod_cast hlt'
      omega
    exact Finset.card_eq_zero.1 h0
  refine ⟨t, fun x => ?_⟩
  have hxu : x ∉ unc E t := by simp [hempty]
  simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
  exact hxu

/-- `cov_i` with a colouring: each `x` is given the index of a shift that covers it. -/
lemma cov_col : ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ (t : Fin q → ℕ) (c : ℕ → Fin q), ∀ x ∈ Finset.Icc 1 N, ∃ b ∈ A, x + N = b + t (c x) := by
  intro N hN A hA hne
  obtain ⟨q, hq, hb, t, ht⟩ := cov_i N hN A hA hne
  refine ⟨q, hq, hb, t,
    fun x => if h : x ∈ Finset.Icc 1 N then (ht x h).choose else ⟨0, hq⟩, fun x hx => ?_⟩
  beta_reduce
  rw [dif_pos hx]
  exact (ht x hx).choose_spec

/-- `3 ≤ 4^j` and `4 · 4^j log(4^j) ≤ 8 j 4^j` for `j ≥ 1`. -/
lemma four_pow_bound (j : ℕ) (hj : 1 ≤ j) : 3 ≤ 4 ^ j ∧
    4 * ((4 ^ j : ℕ) : ℝ) * Real.log ((4 ^ j : ℕ) : ℝ) ≤ 8 * (j : ℝ) * (4 : ℝ) ^ j := by
  have h3 : 3 ≤ 4 ^ j := by
    calc 3 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨h3, ?_⟩
  have e : ((4 ^ j : ℕ) : ℝ) = (4 : ℝ) ^ j := by norm_num
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hlog : Real.log ((4 : ℝ) ^ j) ≤ 2 * j := by
    rw [Real.log_pow]
    have h4 : Real.log 4 ≤ 2 := by
      have h := Real.log_two_lt_d9
      have e4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [e4]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hj0]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hlog h4pos.le]

theorem cov_k1 : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (c : ℕ → Fin q) (s : Fin q → ℕ), (q : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, x + s (c x) = y + N := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, hq, hb, t, c, h⟩ := cov_col N hN A hA hne
  refine ⟨q, c, fun j => 2 * N - t j, hb, fun x hx => ?_⟩
  obtain ⟨b, hbA, e⟩ := h x hx
  have h1 := Finset.mem_Icc.1 hx
  have h2 := Finset.mem_Icc.1 (hA hbA)
  exact ⟨b, hbA, by beta_reduce; omega⟩

theorem cov_k2 : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (shift : Fin q → ℕ), 0 < q ∧ (q : ℝ) * A.card ≤ 4 * N * Real.log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ j, ∃ b ∈ A, x + shift j = b + N := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, hq, hb, t, c, h⟩ := cov_col N hN A hA hne
  refine ⟨q, fun j => 2 * N - t j, hq, hb, fun x hx => ?_⟩
  obtain ⟨b, hbA, e⟩ := h x hx
  have h1 := Finset.mem_Icc.1 hx
  have h2 := Finset.mem_Icc.1 (hA hbA)
  exact ⟨c x, b, hbA, by beta_reduce; omega⟩

theorem cov_k3 : ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ (q : ℕ) (shift : Fin q → ℕ), 0 < q ∧ (q : ℝ) * S.card ≤ 8 * N * Real.log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i : Fin q, ∃ y ∈ S, x + shift i = N + y := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, hq, hb, t, c, h⟩ := cov_col N hN A hA hne
  have h0 : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  refine ⟨q, fun j => 2 * N - t j, hq, by linarith, fun x hx => ?_⟩
  obtain ⟨b, hbA, e⟩ := h x hx
  have h1 := Finset.mem_Icc.1 hx
  have h2 := Finset.mem_Icc.1 (hA hbA)
  exact ⟨c x, b, hbA, by beta_reduce; omega⟩

theorem cov_k4 : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ℕ), (q : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ (j : Fin q) (b : ℕ), b ∈ A ∧ N + x = t j + b := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, hq, hb, t, ht⟩ := cov_i N hN A hA hne
  refine ⟨q, t, hb, fun x hx => ?_⟩
  obtain ⟨j, b, hbA, e⟩ := ht x hx
  exact ⟨j, b, hbA, by beta_reduce; omega⟩

theorem cov_k5 : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, (q : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q, ∃ y ∈ A, x + N = y + t j := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, hq, hb, t, ht⟩ := cov_i N hN A hA hne
  exact ⟨q, hb, t, ht⟩

theorem cov_k6 : ∀ j : ℕ, 1 ≤ j → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → S.Nonempty →
    ∃ (m : ℕ) (t : Fin m → ℤ), 0 < m ∧ m * S.card ≤ 8 * j * 4 ^ j ∧
      ∀ x ∈ Finset.Icc 1 (4 ^ j : ℕ), ∃ c : Fin m, ∃ b ∈ S, (x : ℤ) = b + t c := by
  intro j hj S hS hne
  obtain ⟨h3, hbd⟩ := four_pow_bound j hj
  obtain ⟨q, hq, hb, t, ht⟩ := cov_i (4 ^ j) h3 S hS hne
  refine ⟨q, fun i => (t i : ℤ) - ((4 ^ j : ℕ) : ℤ), hq, ?_, fun x hx => ?_⟩
  · have h : ((q * S.card : ℕ) : ℝ) ≤ ((8 * j * 4 ^ j : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  · obtain ⟨i, b, hbS, e⟩ := ht x hx
    exact ⟨i, b, hbS, by beta_reduce; omega⟩

theorem cov_k7 : ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    ∃ (r : ℕ) (f : ℕ → Fin r) (t : Fin r → ℤ),
      (r : ℝ) ≤ (2 * N / (S.card : ℝ)) * (2 * (1 + Real.log N)) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, (s : ℤ) = (x : ℤ) + t (f x) := by
  intro N S hN hS hpos
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hmN := card_le_N hS
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hy1 : (1 : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / S.card := by
    rw [le_div_iff₀ hm]
    nlinarith
  have hy0 : (0 : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / S.card := by linarith
  have hc1 := Nat.le_ceil (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / S.card)
  have hc2 := Nat.ceil_lt_add_one hy0
  have hq : 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤
      (⌈2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / S.card⌉₊ : ℝ) * S.card := by
    have h := mul_le_mul_of_nonneg_right hc1 hm.le
    rwa [div_mul_cancel₀ _ hm.ne'] at h
  obtain ⟨c, s, hcs⟩ := cov_ii N _ (by omega) S hS hq
  refine ⟨_, c, fun i => (s i : ℤ) - (N : ℤ), ?_, fun x hx => ?_⟩
  · have e : (2 * (N : ℝ) / (S.card : ℝ)) * (2 * (1 + Real.log (N : ℝ))) =
        2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / S.card) := by
      field_simp
    rw [e]
    linarith
  · obtain ⟨y, hy, e⟩ := hcs x hx
    exact ⟨y, hy, by beta_reduce; omega⟩

theorem cov_k8 : ∀ j : ℕ, 1 ≤ j → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → S.Nonempty →
    ∃ t : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ y ∈ S, x + 4 ^ j = t x + y) ∧
      (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) * S.card ≤ 8 * (j : ℝ) * (4 : ℝ) ^ j := by
  intro j hj S hS hne
  obtain ⟨h3, hbd⟩ := four_pow_bound j hj
  obtain ⟨q, hq, hb, t, c, h⟩ := cov_col (4 ^ j) h3 S hS hne
  refine ⟨fun x => t (c x), fun x hx => ?_, ?_⟩
  · obtain ⟨b, hbS, e⟩ := h x hx
    exact ⟨b, hbS, by beta_reduce; omega⟩
  · have hsub : (Finset.Icc 1 (4 ^ j)).image (fun x => t (c x)) ⊆ Finset.univ.image t := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨c x, Finset.mem_univ _, rfl⟩
    have hle : ((Finset.Icc 1 (4 ^ j)).image (fun x => t (c x))).card ≤ q := by
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fin]
    have hle' : ((((Finset.Icc 1 (4 ^ j)).image (fun x => t (c x))).card : ℕ) : ℝ) ≤ q := by
      exact_mod_cast hle
    have hm0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_right hle' hm0
    linarith

theorem cov_k9 : ∀ j : ℕ, 1 ≤ j → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) → A.Nonempty →
    ∃ q : ℕ, (q : ℝ) * A.card ≤ 8 * j * (4 : ℝ) ^ j ∧ ∃ t : Fin q → ℤ, ∃ c : ℕ → Fin q,
      ∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ y ∈ A, (y : ℤ) = x + t (c x) := by
  intro j hj A hA hne
  obtain ⟨h3, hbd⟩ := four_pow_bound j hj
  obtain ⟨q, hq, hb, t, c, h⟩ := cov_col (4 ^ j) h3 A hA hne
  refine ⟨q, by linarith, fun i => ((4 ^ j : ℕ) : ℤ) - (t i : ℤ), c, fun x hx => ?_⟩
  obtain ⟨b, hbA, e⟩ := h x hx
  exact ⟨b, hbA, by beta_reduce; omega⟩

end E142Cov

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

/-- Trivial upper bound: `r k N ≤ N`. -/
lemma r_le (k N : ℕ) : Erdos142.r k N ≤ N := by
  obtain ⟨S, hS, -, hc⟩ := exists_card_eq_r k N
  rw [← hc]
  simpa using Finset.card_le_card hS


lemma free_of_lt_two {k : ℕ} (hk : k < 2) (S : Set ℕ) : S.IsAPOfLengthFree k := by
  interval_cases k
  · simpa using Set.isAPOfLengthFree_zero S
  · simpa using Set.isAPOfLengthFree_one S

lemma card_le_max {k : ℕ} {S C : Finset ℕ} (hC : C ⊆ S) (hfree : (C : Set ℕ).IsAPOfLengthFree k) :
    C.card ≤ Finset.maxAPFreeCard k S := by
  classical
  unfold Finset.maxAPFreeCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hC, hfree⟩)

theorem main : ∀ k N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    Erdos142.r k N * S.card ≤ 2 * N * Finset.maxAPFreeCard k S := by
  intro k N S hS
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 : S.card ≤ Finset.maxAPFreeCard k S :=
      card_le_max (Finset.Subset.refl S) (free_of_lt_two hk _)
    have h2 := r_le k N
    calc Erdos142.r k N * S.card ≤ N * Finset.maxAPFreeCard k S := Nat.mul_le_mul h2 h1
      _ ≤ 2 * N * Finset.maxAPFreeCard k S := by
          have := Nat.zero_le (N * Finset.maxAPFreeCard k S)
          nlinarith
  · obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
    rw [isAPOfLengthFree_iff hk] at hBfree
    have hfib : ∀ t ∈ Finset.range (2 * N),
        ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card ≤ Finset.maxAPFreeCard k S := by
      intro t _
      have hCfree : ((S.filter (fun s => ∃ b ∈ B, s + N = b + t) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
        rw [isAPOfLengthFree_iff hk]
        intro a d hd hall
        have h0 := hall 0 (by omega)
        simp only [zero_mul, add_zero, Finset.coe_filter, Set.mem_ofPred_eq] at h0
        obtain ⟨-, b0, hb0, e0⟩ := h0
        apply hBfree b0 d hd
        intro i hi
        have hi' := hall i hi
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi'
        obtain ⟨-, bi, hbi, ei⟩ := hi'
        have e : b0 + i * d = bi := by omega
        rw [e]
        exact Finset.mem_coe.2 hbi
      refine le_trans ?_ (card_le_max (Finset.filter_subset _ S) hCfree)
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        obtain ⟨hmem, hxt⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨hxS, hxB⟩ := Finset.mem_product.1 hmem
        have hb := Finset.mem_Icc.1 (hB hxB)
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxS, x.2, hxB, ?_⟩)
        omega
      · intro x hx y hy hxy
        obtain ⟨hmx, hx2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨hmy, hy2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        have hbx := Finset.mem_Icc.1 (hB (Finset.mem_product.1 hmx).2)
        have hby := Finset.mem_Icc.1 (hB (Finset.mem_product.1 hmy).2)
        have h1 : x.1 = y.1 := hxy
        refine Prod.ext h1 ?_
        omega
    have hmaps : ∀ x ∈ S ×ˢ B, x.1 + N - x.2 ∈ Finset.range (2 * N) := by
      intro x hx
      obtain ⟨hxS, hxB⟩ := Finset.mem_product.1 hx
      have hs := Finset.mem_Icc.1 (hS hxS)
      have hb := Finset.mem_Icc.1 (hB hxB)
      rw [Finset.mem_range]
      omega
    have hcount := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_product] at hcount
    calc Erdos142.r k N * S.card = S.card * B.card := by rw [hBcard, Nat.mul_comm]
      _ = ∑ t ∈ Finset.range (2 * N), ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card := hcount
      _ ≤ ∑ _t ∈ Finset.range (2 * N), Finset.maxAPFreeCard k S := Finset.sum_le_sum hfib
      _ = 2 * N * Finset.maxAPFreeCard k S := by simp

/-- For `x ∈ [1, N]` the translates `τ < 2 N` with `x + N = s + τ` for some `s ∈ S` correspond to `S`. -/
lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)).card = S.card := by
  have hx' := Finset.mem_Icc.1 hx
  have e : (Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)
      = S.image (fun s => x + N - s) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, s, hs, h⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      have := Finset.mem_Icc.1 (hS hs)
      exact ⟨by omega, s, hs, by omega⟩
  rw [e]
  refine Finset.card_image_of_injOn (fun s hs s' hs' h => ?_)
  have h1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs))
  have h2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs'))
  have h' : x + N - s = x + N - s' := h
  omega

/-- Double counting over the `2 N` translates: the weights of the sets
`W_τ = {x ∈ W : x + N = s + τ for some s ∈ S}` add up to `|S|` times the weight of `W`. -/
lemma wa_sum (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = (S.card : ℝ) * ∑ x ∈ W, w x := by
  calc ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W,
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) :=
        Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _)
    _ = ∑ x ∈ W, ∑ τ ∈ Finset.range (2 * N),
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) := Finset.sum_comm
    _ = ∑ x ∈ W, (S.card : ℝ) * w x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, fiber_card N x S hS (hW hx), nsmul_eq_mul]
    _ = (S.card : ℝ) * ∑ x ∈ W, w x := by rw [Finset.mul_sum]

/-- Some translate carries at least the average weight. -/
lemma wa (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∃ τ : ℕ, (S.card : ℝ) * ∑ x ∈ W, w x ≤
      2 * (N : ℝ) * ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  obtain ⟨τ, -, hle⟩ : ∃ τ ∈ Finset.range (2 * N),
      (S.card : ℝ) * (∑ x ∈ W, w x) / (2 * N) ≤
        ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [wa_sum N S W w hS hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  rw [div_le_iff₀ (by positivity)] at hle
  exact ⟨τ, le_of_le_of_eq hle (by ring)⟩

/-- Weighted form: a progression-free `A ⊆ T` carries the share `r_k(N) / (2 N)` of the weight of `T`. -/
theorem wfree : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk hN T hT w _
  have hk2 : 2 ≤ k := by omega
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  rw [isAPOfLengthFree_iff hk2] at hBfree
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [isAPOfLengthFree_iff hk2]
    intro a d hd hall
    have h0 := hall 0 (by omega)
    simp only [zero_mul, add_zero, Finset.coe_filter, Set.mem_ofPred_eq] at h0
    obtain ⟨-, b0, hb0, e0⟩ := h0
    apply hBfree b0 d hd
    intro i hi
    have hi' := hall i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi'
    obtain ⟨-, bi, hbi, ei⟩ := hi'
    have e : b0 + i * d = bi := by omega
    rw [e]
    exact Finset.mem_coe.2 hbi
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

end E142Trans


namespace E142Trans

/-- A set each of whose points is a fixed translate of a point of a `k`-AP-free set is `k`-AP-free. -/
lemma free_of_shift' {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} {T : Set ℕ} {u v : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hT : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    T.IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff hk] at hS ⊢
  intro a d hd hall
  obtain ⟨s0, hs0, e0⟩ := hT (a + 0 * d) (hall 0 (by omega))
  apply hS s0 d hd
  intro i hi
  obtain ⟨si, hsi, ei⟩ := hT (a + i * d) (hall i hi)
  have e : s0 + i * d = si := by omega
  rw [e]
  exact Finset.mem_coe.2 hsi

/-- `r k N ≥ 1` for `k ≥ 2`, `N ≥ 1`: a singleton has no progression. -/
lemma one_le_r (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) : 1 ≤ Erdos142.r k N := by
  have h := card_le_r (k := k) (N := N) {1}
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.2 ⟨le_refl 1, hN⟩)
    (by
      rw [isAPOfLengthFree_iff hk]
      intro a d hd hall
      have h0 := hall 0 (by omega)
      have h1 := hall 1 (by omega)
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
      omega)
  simpa using h

/-- Halving: `r k (2 M) ≤ 2 r k M` (lower half, and upper half moved down by `M`). -/
lemma r_double (k M : ℕ) (hk : 2 ≤ k) : Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M := by
  obtain ⟨S, hS, hSf, hc⟩ := exists_card_eq_r k (2 * M)
  have h1 : (S.filter (fun x => x ≤ M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_Icc.1 (hS hxS)
      exact Finset.mem_Icc.2 ⟨this.1, hxM⟩
    · exact free_of_shift' hk hSf (u := 0) (v := 0)
        (fun x hx => ⟨x, (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1, rfl⟩)
  have h2 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_Icc.1 (hS hxS)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · refine free_of_shift' hk hSf (u := M) (v := 0) (fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      exact ⟨x, hxS, by omega⟩
  have h3 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card =
      (S.filter (fun x => M < x)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    simp only at hxy
    omega
  have h4 : (S.filter (fun x => x ≤ M)).card + (S.filter (fun x => M < x)).card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
    simpa [not_le] using h
  omega

theorem r_two : ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M :=
  fun k hk M => r_double k M (by omega)

theorem r_four : ∀ k N : ℕ, 3 ≤ k → Erdos142.r k (4 * N) ≤ 4 * Erdos142.r k N := by
  intro k N hk
  have h1 := r_double k (2 * N) (by omega)
  have h2 := r_double k N (by omega)
  have e : 4 * N = 2 * (2 * N) := by ring
  rw [e]
  omega

lemma max_le_r (k b : ℕ) : Finset.maxAPFreeCard k (Finset.Icc 1 b) ≤ Erdos142.r k b := by
  classical
  unfold Finset.maxAPFreeCard
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hC
  exact card_le_r C (Finset.mem_powerset.1 hsub) hfree

/-- Scaling: `r k N · b ≤ 2 N · r k b` for `b ≤ N` (from `main` with `S = {1, …, b}`). -/
theorem r_scale : ∀ k b N : ℕ, 3 ≤ k → 0 < b → b ≤ N →
    Erdos142.r k N * b ≤ 2 * N * Erdos142.r k b := by
  intro k b N _ _ hbN
  have h := main k N (Finset.Icc 1 b) (Finset.Icc_subset_Icc_right hbN)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h.trans (Nat.mul_le_mul_left _ (max_le_r k b))

theorem r_ratio : ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    (Erdos142.r k N : ℝ) / (2 * N) ≤ (Erdos142.r k M : ℝ) / M := by
  intro k M N hk hM hMN
  have h := r_scale k M N hk hM hMN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < 2 * (N : ℝ) := by
    have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    linarith
  rw [div_le_div_iff₀ hNr hMr]
  have h' : (Erdos142.r k N : ℝ) * M ≤ 2 * N * Erdos142.r k M := by exact_mod_cast h
  linarith

/-- A maximal `k`-AP-free set translated into `(t, t + N]`. -/
theorem ext_Ioc : ∀ k N t : ℕ, 3 ≤ k → ∃ A : Finset ℕ, A ⊆ Finset.Ioc t (t + N) ∧
    (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = Erdos142.r k N := by
  intro k N t hk
  obtain ⟨S, hS, hSf, hc⟩ := exists_card_eq_r k N
  refine ⟨S.image (fun x => x + t), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hS hx)
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  · refine free_of_shift' (by omega) hSf (u := 0) (v := t) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective t), hc]

/-- Dyadic weight: a maximal set translated into `(2^t, 2^(t+1)]` has every `⌊log₂ n⌋ ≥ t` and `n ≤ 2 · 2^t`. -/
theorem logsum : ∀ k t : ℕ, 4 ≤ k → ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k ∧
    (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ) ≤
      (2 * (2 : ℝ) ^ t) * ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
  intro k t hk
  obtain ⟨S, hS, hSf, hc⟩ := ext_Ioc k (2 ^ t) (2 ^ t) (by omega)
  refine ⟨S, hSf, ?_⟩
  have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ t := by positivity
  have hterm : ∀ n ∈ S, (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤
      ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 (hS hn)
    have hlog : t ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ t := by
      have h : n ≤ 2 * 2 ^ t := by omega
      exact_mod_cast h
    have hl : (t : ℝ) ^ 3 ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 := by
      have h : (t : ℝ) ≤ (Nat.log 2 n : ℕ) := by exact_mod_cast hlog
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
    exact div_le_div₀ (by positivity) hl hnpos hn2
  have hsum : (S.card : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t)) ≤
      ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    have h := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  rw [hc] at hsum
  have h := mul_le_mul_of_nonneg_left hsum hpos.le
  have e : 2 * (2 : ℝ) ^ t * ((Erdos142.r k (2 ^ t) : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t))) =
      (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ) := by
    field_simp
  linarith

/-- `wfree` for `k ≥ 2` (its proof uses nothing more). -/
theorem wfree2 : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ,
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk2 hN T hT w
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · refine free_of_shift' hk2 hBfree (u := N) (v := τ) (fun x hx => ?_)
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

/-- The same on `{0, …, N - 1}` with all of it as the ground set. -/
theorem wrange : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n := by
  intro k N hk hN w _
  obtain ⟨A', hA', hfree, hineq⟩ :=
    wfree2 k N hk hN (Finset.Icc 1 N) (Finset.Subset.refl _) (fun x => w (x - 1))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum1 : ∑ x ∈ Finset.Icc 1 N, w (x - 1) = ∑ n ∈ Finset.range N, w n := by
    refine Finset.sum_nbij' (fun x => x - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := Finset.mem_Icc.1 hx
      exact Finset.mem_range.2 (by omega)
    · intro n hn
      have := Finset.mem_range.1 hn
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro x hx
      have := Finset.mem_Icc.1 hx
      show x - 1 + 1 = x
      omega
    · intro n _
      show n + 1 - 1 = n
      omega
    · intro x _
      rfl
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (A' : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hx))
    have h2 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hy))
    simp only at hxy
    omega
  refine ⟨A'.image (fun x => x - 1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hA' hx)
    exact Finset.mem_range.2 (by omega)
  · refine free_of_shift' hk hfree (u := 1) (v := 0) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := Finset.mem_Icc.1 (hA' hx)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.sum_image hinj]
    beta_reduce at hineq
    rw [hsum1, div_mul_eq_mul_div, div_le_iff₀ hNr] at hineq
    linarith

/-- Telescoped weights `F (n + 1) - F n` of a monotone `F` with `F 0 = 0`. -/
theorem wtele : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ F : ℕ → ℝ, Monotone F → F 0 = 0 →
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n) := by
  intro k N hk hN F hF hF0
  obtain ⟨B, hB, hfree, h⟩ := wrange k N (by omega) hN (fun n => F (n + 1) - F n)
    (fun n => sub_nonneg.2 (hF (Nat.le_succ n)))
  refine ⟨B, hB, hfree, ?_⟩
  rw [Finset.sum_range_sub, hF0, sub_zero] at h
  exact h

end E142Trans

namespace E142Col

/-- Colour `{1, …, N}` with `q` colours, `q · r k N ≤ 4 N log N`, so that every colour class lies in a
translate of one fixed extremal `k`-AP-free set, hence is `k`-AP-free. -/
lemma col_class (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) :
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k := by
  obtain ⟨S, hS, hSf, hc⟩ := E142Trans.exists_card_eq_r k N
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hc]
    exact E142Trans.one_le_r k N hk (by omega)
  obtain ⟨q, hq, hb, t, c, h⟩ := E142Cov.cov_col N hN S hS hne
  rw [hc] at hb
  refine ⟨q, c, hb, fun j => ?_⟩
  refine E142Trans.free_of_shift' hk hSf (u := N) (v := t j) (fun x hx => ?_)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨b, hbS, e⟩ := h x (Finset.mem_Icc.2 ⟨hx1.1, hx1.2⟩)
  exact ⟨b, hbS, by rw [← hx2]; exact e⟩

/-- With `k`-AP-free colour classes there is no monochromatic `k`-term progression in `{1, …, N}`. -/
lemma no_mono {k N q : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin q)
    (hcl : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d)
    (hall : ∀ i < k, a + i * d ≤ N ∧ c (a + i * d) = c a) : False := by
  have h := hcl (c a)
  rw [E142Trans.isAPOfLengthFree_iff hk] at h
  refine h a d hd (fun i hi => ?_)
  show (1 ≤ a + i * d ∧ a + i * d ≤ N) ∧ c (a + i * d) = c a
  exact ⟨⟨le_trans ha (Nat.le_add_right a (i * d)), (hall i hi).1⟩, (hall i hi).2⟩

lemma no_mono' {k N q : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin q)
    (hcl : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hN : a + (k - 1) * d ≤ N)
    (hall : ∀ i < k, c (a + i * d) = c a) : False := by
  refine no_mono hk c hcl a d ha hd (fun i hi => ⟨?_, hall i hi⟩)
  have h : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem col_a : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ q : ℕ, ∃ c : ℕ → Fin q,
    (q : ℝ) * Erdos142.r k N ≤ 4 * N * Real.log N ∧
      ¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧ ∀ i < k, c (a + i * d) = c a := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  refine ⟨q, c, hb, ?_⟩
  rintro ⟨a, d, ha, hd, hle, hall⟩
  exact no_mono' (by omega) c hcl a d ha hd hle hall

theorem col_b : ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∀ᶠ N : ℕ in Filter.atTop, ∃ (q : ℕ) (c : ℕ → Fin q),
    (∀ i, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i}.IsAPOfLengthFree k) ∧
      (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * N * Real.log N := by
  intro k hk _
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  exact ⟨q, c, hcl, hb⟩

theorem col_c : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ q : ℕ,
    (q : ℝ) * Erdos142.r k N ≤ 4 * N * Real.log N ∧ ∃ f : ℕ → Fin q, ∀ a d : ℕ, 1 ≤ a → 0 < d →
      a + (k - 1) * d ≤ N → ¬ ∀ i < k, f (a + i * d) = f a := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  exact ⟨q, hb, c, fun a d ha hd hle hall => no_mono' (by omega) c hcl a d ha hd hle hall⟩

theorem col_d : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ (q : ℕ) (c : ℕ → Fin q),
    (Erdos142.r k N : ℝ) * q ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N → ∃ i < k, c (a + i * d) ≠ c a := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  refine ⟨q, c, by rw [mul_comm]; exact hb, fun a d ha hd hle => ?_⟩
  by_contra hno
  refine no_mono' (by omega) c hcl a d ha hd hle (fun i hi => ?_)
  by_contra hi2
  exact hno ⟨i, hi, hi2⟩

theorem col_e : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ (t : ℕ) (A : Fin t → Set ℕ),
    (∀ x ∈ Set.Icc 1 N, ∃ i, x ∈ A i) ∧ (∀ i, (A i).IsAPOfLengthFree k) ∧
      (t : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  exact ⟨q, fun j => {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}, fun x hx => ⟨c x, hx, rfl⟩, hcl, hb⟩

theorem col_f : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ (q : ℕ) (c : ℕ → Fin q),
    (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * Real.log (N : ℝ) * (N : ℝ) ∧
      ¬ ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ ∀ i < k, a + i * d ≤ N ∧ c (a + i * d) = c a := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  refine ⟨q, c, le_trans hb (le_of_eq (by ring)), ?_⟩
  rintro ⟨a, d, ha, hd, hall⟩
  exact no_mono (by omega) c hcl a d ha hd hall

theorem col_g : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ (q : ℕ) (f : ℕ → Fin q),
    (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j}.IsAPOfLengthFree k := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  exact col_class k N (by omega) hN

end E142Col

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3.H1 :=
  E142Col.col_a
