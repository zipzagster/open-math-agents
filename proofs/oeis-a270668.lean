import OMAStatements.S_oeis_a270668

/-!
Proof of `OMA.S_oeis_a270668.main`: generating function identity for `∑ k, T (2 * k) 2 * X ^ k`,
where `T (2 * k) 2` counts domino tilings of the `(4k + 1) × 5` grid with the central square free.

1. Column-by-column DP expresses `T n 2` via the 32-state width-5 domino transfer matrix `A`
   and center-hole transition `H`: `T n 2 = (A ^ n *ᵥ (H *ᵥ (A ^ n *ᵥ e_0))) 0`.
2. For even shifts `n = 2 * k`, `A ^ (2 * k) *ᵥ e_0` stays inside a 4-dimensional Krylov-symmetric
   subspace spanned by `B : Fin 32 → Fin 4 → ℤ` with `4 × 4` update `K`, reducing `T (2 * k) 2`
   to the quadratic form `(K ^ k *ᵥ e4_0) ⬝ᵥ Q4 *ᵥ (K ^ k *ᵥ e4_0)`.
3. Lifting to the 10-dimensional symmetric square `Sym^2(K)` (`S2mat`) turns `T (2 * k) 2` into a
   linear functional of `S2mat ^ k`. Direct kernel verification of the degree-9 annihilator `D(S2mat) = 0`
   and base coefficients `k = 0..8` proves the power series identity.
-/

namespace OEISA270668Proof

open OMA.S_oeis_a270668

section BitmasksAndVert

def encodeMask (f : Fin 5 → Bool) : Fin 32 :=
  ⟨∑ r : Fin 5, if f r then 2 ^ r.1 else 0, by
    calc ∑ r : Fin 5, (if f r then 2 ^ r.1 else 0)
        ≤ ∑ r : Fin 5, 2 ^ r.1 := Finset.sum_le_sum fun r _ => by
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
      _ < 32 := by decide⟩

lemma testBit_encodeMask (f : Fin 5 → Bool) (r : Fin 5) :
    (encodeMask f).1.testBit r.1 = f r := by
  revert f r
  decide

lemma encodeMask_decode (m : Fin 32) :
    encodeMask (fun r : Fin 5 => m.1.testBit r.1) = m := by
  revert m
  decide

def vertMatch (b : Fin 4 → Bool) (r : Fin 5) : Fin 5 :=
  match r with
  | 0 => if b 0 then 1 else 0
  | 1 => if b 0 then 0 else if b 1 then 2 else 1
  | 2 => if b 1 then 1 else if b 2 then 3 else 2
  | 3 => if b 2 then 2 else if b 3 then 4 else 3
  | 4 => if b 3 then 3 else 4

def vertValid (b : Fin 4 → Bool) : Bool :=
  !(b 0 && b 1) && !(b 1 && b 2) && !(b 2 && b 3)

def vertCov (b : Fin 4 → Bool) (r : Fin 5) : Bool :=
  vertMatch b r != r

def colWays (hole inM outM : Fin 32) : ℕ :=
  let ok : Bool := Fin.foldl 5 (fun acc r =>
    let h := hole.1.testBit r.1
    let i := inM.1.testBit r.1
    let o := outM.1.testBit r.1
    acc && !((h && i) || (h && o) || (i && o))) true
  if !ok then 0 else
  (Finset.univ.filter (fun b : Fin 4 → Bool =>
    vertValid b && Fin.foldl 5 (fun acc r =>
      let occ := hole.1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1
      acc && (vertCov b r == !occ)) true)).card

def vertFast (hole inM outM : ℕ) : ℤ :=
  if (hole &&& inM) != 0 || (hole &&& outM) != 0 || (inM &&& outM) != 0 then 0
  else
    let rem := 31 ^^^ (hole ||| inM ||| outM)
    if rem == 0 || rem == 3 || rem == 6 || rem == 12 || rem == 15 ||
       rem == 24 || rem == 27 || rem == 30 then 1 else 0

lemma colWays_zero_eq (i j : Fin 32) : (colWays 0 i j : ℤ) = vertFast 0 i.1 j.1 := by
  revert i j
  decide +kernel

lemma colWays_four_eq (i j : Fin 32) : (colWays 4 i j : ℤ) = vertFast 4 i.1 j.1 := by
  revert i j
  decide +kernel

lemma foldl5_all_iff (p : Fin 5 → Bool) :
    Fin.foldl 5 (fun acc r => acc && p r) true = true ↔ ∀ r : Fin 5, p r = true := by
  revert p
  decide

def IsVertInv (avail : Fin 5 → Bool) (g : Fin 5 → Fin 5) : Prop :=
  (∀ r, avail r = false → g r = r) ∧
  (∀ r, avail r = true → ((g r).1 + 1 = r.1 ∨ r.1 + 1 = (g r).1) ∧ g (g r) = r)

lemma isVertInv_invol {avail : Fin 5 → Bool} {g : Fin 5 → Fin 5}
    (hg : IsVertInv avail g) (r : Fin 5) : g (g r) = r := by
  cases h : avail r
  · rw [hg.1 r h, hg.1 r h]
  · exact (hg.2 r h).2

lemma isVertInv_ne {avail : Fin 5 → Bool} {g : Fin 5 → Fin 5}
    (hg : IsVertInv avail g) {r : Fin 5} (hr : avail r = true) : g r ≠ r := by
  intro h
  rcases (hg.2 r hr).1 with h1 | h1 <;> omega

lemma vertMatch_isVertInv (b : Fin 4 → Bool) (hb : vertValid b = true) :
    IsVertInv (vertCov b) (vertMatch b) := by
  unfold IsVertInv
  revert b hb
  decide

def bOfG (g : Fin 5 → Fin 5) : Fin 4 → Bool :=
  fun i => decide (g i.castSucc = i.succ)

lemma bOfG_vertMatch (b : Fin 4 → Bool) (hb : vertValid b = true) :
    bOfG (vertMatch b) = b := by
  revert b hb
  decide

lemma vertValid_bOfG {avail : Fin 5 → Bool} {g : Fin 5 → Fin 5} (hg : IsVertInv avail g) :
    vertValid (bOfG g) = true := by
  have hstep : ∀ i : Fin 4, bOfG g i = true → avail i.castSucc = true ∧ g i.succ = i.castSucc := by
    intro i hi
    have hgi : g i.castSucc = i.succ := of_decide_eq_true hi
    have hav : avail i.castSucc = true := by
      by_contra hf
      have := hg.1 i.castSucc (Bool.eq_false_iff.mpr hf)
      rw [hgi] at this
      exact absurd this (by simp [Fin.ext_iff])
    exact ⟨hav, by rw [← hgi]; exact (hg.2 i.castSucc hav).2⟩
  have hb01 : bOfG g 0 = false ∨ bOfG g 1 = false := by
    by_cases h0 : bOfG g 0
    · right
      have hg1 := (hstep 0 h0).2
      exact decide_eq_false (by
        rw [show (Fin.castSucc 1 : Fin 5) = Fin.succ 0 from rfl, hg1]
        decide)
    · exact Or.inl (Bool.eq_false_iff.mpr h0)
  have hb12 : bOfG g 1 = false ∨ bOfG g 2 = false := by
    by_cases h1 : bOfG g 1
    · right
      have hg2 := (hstep 1 h1).2
      exact decide_eq_false (by
        rw [show (Fin.castSucc 2 : Fin 5) = Fin.succ 1 from rfl, hg2]
        decide)
    · exact Or.inl (Bool.eq_false_iff.mpr h1)
  have hb23 : bOfG g 2 = false ∨ bOfG g 3 = false := by
    by_cases h2 : bOfG g 2
    · right
      have hg3 := (hstep 2 h2).2
      exact decide_eq_false (by
        rw [show (Fin.castSucc 3 : Fin 5) = Fin.succ 2 from rfl, hg3]
        decide)
    · exact Or.inl (Bool.eq_false_iff.mpr h2)
  simp only [vertValid, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  exact ⟨⟨hb01, hb12⟩, hb23⟩

lemma vertMatch_bOfG {avail : Fin 5 → Bool} {g : Fin 5 → Fin 5} (hg : IsVertInv avail g) :
    vertMatch (bOfG g) = g := by
  funext r
  have hinv := isVertInv_invol hg
  have hstep : ∀ (i : Fin 4), bOfG g i = true ↔ g i.castSucc = i.succ := by
    intro i; simp [bOfG]
  have hback : ∀ (i : Fin 4), bOfG g i = true ↔ g i.succ = i.castSucc := by
    intro i
    rw [hstep i]
    constructor
    · intro h; rw [← h]; exact hinv i.castSucc
    · intro h; rw [← h]; exact hinv i.succ
  have hadj : ∀ s : Fin 5, g s = s ∨ ((g s).1 + 1 = s.1 ∨ s.1 + 1 = (g s).1) := by
    intro s
    cases hs : avail s
    · exact Or.inl (hg.1 s hs)
    · exact Or.inr (hg.2 s hs).1
  fin_cases r
  · dsimp only [vertMatch]
    split_ifs with h0
    · exact (hstep 0).mp h0 |>.symm
    · have hne : g 0 ≠ 1 := fun h => h0 ((hstep 0).mpr h)
      rcases hadj 0 with h | (h | h)
      · exact h.symm
      · omega
      · exfalso; exact hne (Fin.ext (by omega))
  · dsimp only [vertMatch]
    split_ifs with h0 h1
    · exact (hback 0).mp h0 |>.symm
    · exact (hstep 1).mp h1 |>.symm
    · have hn0 : g 1 ≠ 0 := fun h => h0 ((hback 0).mpr h)
      have hn2 : g 1 ≠ 2 := fun h => h1 ((hstep 1).mpr h)
      rcases hadj 1 with h | (h | h)
      · exact h.symm
      · exfalso; exact hn0 (Fin.ext (by omega))
      · exfalso; exact hn2 (Fin.ext (by omega))
  · dsimp only [vertMatch]
    split_ifs with h1 h2
    · exact (hback 1).mp h1 |>.symm
    · exact (hstep 2).mp h2 |>.symm
    · have hn1 : g 2 ≠ 1 := fun h => h1 ((hback 1).mpr h)
      have hn3 : g 2 ≠ 3 := fun h => h2 ((hstep 2).mpr h)
      rcases hadj 2 with h | (h | h)
      · exact h.symm
      · exfalso; exact hn1 (Fin.ext (by omega))
      · exfalso; exact hn3 (Fin.ext (by omega))
  · dsimp only [vertMatch]
    split_ifs with h2 h3
    · exact (hback 2).mp h2 |>.symm
    · exact (hstep 3).mp h3 |>.symm
    · have hn2 : g 3 ≠ 2 := fun h => h2 ((hback 2).mpr h)
      have hn4 : g 3 ≠ 4 := fun h => h3 ((hstep 3).mpr h)
      rcases hadj 3 with h | (h | h)
      · exact h.symm
      · exfalso; exact hn2 (Fin.ext (by omega))
      · exfalso; exact hn4 (Fin.ext (by omega))
  · dsimp only [vertMatch]
    split_ifs with h3
    · exact (hback 3).mp h3 |>.symm
    · have hn3 : g 4 ≠ 3 := fun h => h3 ((hback 3).mpr h)
      rcases hadj 4 with h | (h | h)
      · exact h.symm
      · exfalso; exact hn3 (Fin.ext (by omega))
      · have := (g 4).isLt; omega

lemma vertCov_bOfG {avail : Fin 5 → Bool} {g : Fin 5 → Fin 5} (hg : IsVertInv avail g)
    (r : Fin 5) : vertCov (bOfG g) r = avail r := by
  rw [vertCov, vertMatch_bOfG hg]
  cases hr : avail r
  · rw [hg.1 r hr]; simp
  · have hne := isVertInv_ne hg hr
    simp [hne]

def VertPair (hole inM outM : Fin 32) : Type :=
  { g : Fin 5 → Fin 5 //
    (∀ r : Fin 5,
      ¬ (hole.1.testBit r.1 = true ∧ inM.1.testBit r.1 = true) ∧
      ¬ (hole.1.testBit r.1 = true ∧ outM.1.testBit r.1 = true) ∧
      ¬ (inM.1.testBit r.1 = true ∧ outM.1.testBit r.1 = true)) ∧
    IsVertInv (fun r => !(hole.1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1)) g }

noncomputable instance (hole inM outM : Fin 32) : Fintype (VertPair hole inM outM) := by
  classical
  unfold VertPair
  infer_instance

lemma card_vertPair (hole inM outM : Fin 32) :
    Fintype.card (VertPair hole inM outM) = colWays hole inM outM := by
  classical
  let okPred : Fin 5 → Bool := fun r =>
    !((hole.1.testBit r.1 && inM.1.testBit r.1) ||
      (hole.1.testBit r.1 && outM.1.testBit r.1) ||
      (inM.1.testBit r.1 && outM.1.testBit r.1))
  have hok_iff : Fin.foldl 5 (fun acc r => acc && okPred r) true = true ↔
      ∀ r : Fin 5,
        ¬ (hole.1.testBit r.1 = true ∧ inM.1.testBit r.1 = true) ∧
        ¬ (hole.1.testBit r.1 = true ∧ outM.1.testBit r.1 = true) ∧
        ¬ (inM.1.testBit r.1 = true ∧ outM.1.testBit r.1 = true) := by
    rw [foldl5_all_iff]
    refine forall_congr' fun r => ?_
    cases h1 : hole.1.testBit r.1 <;> cases h2 : inM.1.testBit r.1 <;>
      cases h3 : outM.1.testBit r.1 <;> simp [okPred, h1, h2, h3]
  by_cases hok : Fin.foldl 5 (fun acc r => acc && okPred r) true = true
  · have hok' := hok_iff.mp hok
    let avail : Fin 5 → Bool := fun r => !(hole.1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1)
    let S := Finset.univ.filter (fun b : Fin 4 → Bool =>
      vertValid b && Fin.foldl 5 (fun acc r => acc && (vertCov b r == avail r)) true)
    have heq_col : colWays hole inM outM = S.card := by
      dsimp only [colWays]
      change (if !(Fin.foldl 5 (fun acc r => acc && okPred r) true) then 0 else S.card) = S.card
      rw [hok]
      simp
    rw [heq_col, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨
      fun ⟨g, _, hg⟩ => ⟨bOfG g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Bool.and_eq_true]
        refine ⟨vertValid_bOfG hg, (foldl5_all_iff _).mpr fun r => ?_⟩
        rw [beq_iff_eq]
        exact vertCov_bOfG hg r⟩⟩,
      fun ⟨b, hb⟩ => ⟨vertMatch b, hok', by
        have hb' := Finset.mem_filter.mp hb |>.2
        rw [Bool.and_eq_true, foldl5_all_iff] at hb'
        have hcov : vertCov b = avail := funext fun r => beq_iff_eq.mp (hb'.2 r)
        change IsVertInv avail (vertMatch b)
        rw [← hcov]
        exact vertMatch_isVertInv b hb'.1⟩,
      fun ⟨g, _, hg⟩ => by apply Subtype.ext; exact vertMatch_bOfG hg,
      fun ⟨b, hb⟩ => by
        have hb' := Finset.mem_filter.mp hb |>.2
        rw [Bool.and_eq_true] at hb'
        apply Subtype.ext; exact bOfG_vertMatch b hb'.1⟩
  · have hok_f : Fin.foldl 5 (fun acc r => acc && okPred r) true = false :=
      Bool.eq_false_iff.mpr hok
    have heq0 : colWays hole inM outM = 0 := by
      dsimp only [colWays]
      change (if !(Fin.foldl 5 (fun acc r => acc && okPred r) true) then 0 else _) = 0
      rw [hok_f]
      simp
    rw [heq0, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, hd, _⟩ => hok (hok_iff.mpr hd)⟩

end BitmasksAndVert

section TransferDP

def GridAdj {L : ℕ} (p q : Fin L × Fin 5) : Prop :=
  (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))

lemma gridAdj_irrefl {L : ℕ} (p : Fin L × Fin 5) : ¬ GridAdj p p := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega

lemma gridAdj_symm {L : ℕ} {p q : Fin L × Fin 5} (h : GridAdj p q) : GridAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

def isFixed {L : ℕ} (banned : Fin (L + 1) → Fin 32) (inM : Fin 32)
    (p : Fin (L + 1) × Fin 5) : Bool :=
  (banned p.1).1.testBit p.2.1 || (decide (p.1 = 0) && inM.1.testBit p.2.1)

def IsValidTiling {L : ℕ} (banned : Fin (L + 1) → Fin 32) (inM : Fin 32)
    (f : (Fin (L + 1) × Fin 5) → (Fin (L + 1) × Fin 5)) : Prop :=
  (∀ r : Fin 5, ¬ ((banned 0).1.testBit r.1 = true ∧ inM.1.testBit r.1 = true)) ∧
  (∀ p, isFixed banned inM p = true → f p = p) ∧
  (∀ p, isFixed banned inM p = false → GridAdj p (f p) ∧ f (f p) = p)

lemma isValidTiling_target_nfixed {L : ℕ} {banned : Fin (L + 1) → Fin 32} {inM : Fin 32}
    {f : (Fin (L + 1) × Fin 5) → (Fin (L + 1) × Fin 5)}
    (hf : IsValidTiling banned inM f) {p : Fin (L + 1) × Fin 5}
    (hp : isFixed banned inM p = false) :
    isFixed banned inM (f p) = false := by
  by_contra hfix
  have hfix' : isFixed banned inM (f p) = true := Bool.not_eq_false _ |>.mp hfix
  have hfp := hf.2.1 (f p) hfix'
  rw [(hf.2.2 p hp).2] at hfp
  have hadj := (hf.2.2 p hp).1
  rw [← hfp] at hadj
  exact gridAdj_irrefl p hadj

noncomputable def dp (L : ℕ) (banned : Fin (L + 1) → Fin 32) (inM : Fin 32) : ℕ := by
  classical
  exact Fintype.card { f // IsValidTiling banned inM f }

lemma dp_zero (banned : Fin 1 → Fin 32) (inM : Fin 32) :
    dp 0 banned inM = colWays (banned 0) inM 0 := by
  classical
  rw [dp, ← card_vertPair (banned 0) inM 0]
  refine Fintype.card_congr ⟨
    fun ⟨f, hf⟩ => ⟨fun r => (f (0, r)).2,
      fun r => ⟨hf.1 r, fun h => by simp at h, fun h => by simp at h⟩,
      ⟨fun r hr => by
        have h0b : (0 : Fin 32).1.testBit r.1 = false := by simp
        simp only [h0b, Bool.or_false, Bool.not_eq_false'] at hr
        have hf0 : isFixed banned inM (0, r) = true := by
          simp only [isFixed, decide_true, Bool.true_and, hr]
        exact congrArg Prod.snd (hf.2.1 (0, r) hf0),
       fun r hr => by
        have h0b : (0 : Fin 32).1.testBit r.1 = false := by simp
        simp only [h0b, Bool.or_false, Bool.not_eq_true'] at hr
        have hnf : isFixed banned inM (0, r) = false := by
          simp only [isFixed, decide_true, Bool.true_and, hr]
        have hspec := hf.2.2 (0, r) hnf
        have hfst : (f (0, r)).1 = 0 := Fin.ext (by omega)
        have hff : f (0, (f (0, r)).2) = (0, r) := by
          have : (0, (f (0, r)).2) = f (0, r) := Prod.ext hfst.symm rfl
          rw [this]; exact hspec.2
        refine ⟨?_, congrArg Prod.snd hff⟩
        rcases hspec.1 with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
        · omega
        · omega⟩⟩,
    fun ⟨g, hd, hg⟩ => ⟨fun ⟨_, r⟩ => (0, g r),
      ⟨fun r h => (hd r).1 h,
       fun ⟨c, r⟩ hc => by
        have hc0 : c = 0 := Fin.ext (by omega)
        subst hc0
        have hav : (!( (banned 0).1.testBit r.1 || inM.1.testBit r.1 || (0 : Fin 32).1.testBit r.1 )) = false := by
          simp only [isFixed, decide_true, Bool.true_and] at hc
          simp [hc]
        exact Prod.ext rfl (hg.1 r hav),
       fun ⟨c, r⟩ hc => by
        have hc0 : c = 0 := Fin.ext (by omega)
        subst hc0
        have hav : (!( (banned 0).1.testBit r.1 || inM.1.testBit r.1 || (0 : Fin 32).1.testBit r.1 )) = true := by
          simp only [isFixed, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hc
          simp [hc.1, hc.2]
        have hg2 := hg.2 r hav
        refine ⟨Or.inl ⟨rfl, ?_⟩, Prod.ext rfl hg2.2⟩
        rcases hg2.1 with h | h
        · exact Or.inr h
        · exact Or.inl h⟩⟩,
    fun ⟨f, _⟩ => by
      ext1; funext ⟨c, r⟩
      have hc0 : c = 0 := Fin.ext (by omega)
      have h1 : (f (0, r)).1 = 0 := Fin.ext (by omega)
      subst hc0
      exact Prod.ext h1.symm rfl,
    fun ⟨g, _, _⟩ => by apply Subtype.ext; funext r; rfl⟩

lemma sigma_dp_eq {L : ℕ} {banned : Fin (L + 2) → Fin 32} {inM out1 out2 : Fin 32}
    (ho : out1 = out2)
    {g1 : VertPair (banned 0) inM out1} {g2 : VertPair (banned 0) inM out2}
    (hg : g1.1 = g2.1)
    {f1 : { f' // IsValidTiling (banned ∘ Fin.succ) out1 f' }}
    {f2 : { f' // IsValidTiling (banned ∘ Fin.succ) out2 f' }}
    (hf : f1.1 = f2.1) :
    (⟨out1, (g1, f1)⟩ :
      Σ o, VertPair (banned 0) inM o × { f' // IsValidTiling (banned ∘ Fin.succ) o f' }) =
    ⟨out2, (g2, f2)⟩ := by
  subst ho
  obtain ⟨g1, _⟩ := g1; obtain ⟨g2, _⟩ := g2
  obtain ⟨f1, _⟩ := f1; obtain ⟨f2, _⟩ := f2
  dsimp only at hg hf
  subst hg; subst hf; rfl

lemma dp_succ (L : ℕ) (banned : Fin (L + 2) → Fin 32) (inM : Fin 32) :
    dp (L + 1) banned inM =
      ∑ outM : Fin 32, colWays (banned 0) inM outM * dp L (banned ∘ Fin.succ) outM := by
  classical
  let outFun (f : (Fin (L + 2) × Fin 5) → (Fin (L + 2) × Fin 5)) : Fin 32 :=
    encodeMask (fun r => !(isFixed banned inM (0, r)) && decide ((f (0, r)).1.1 = 1))
  have hout_test : ∀ f r, (outFun f).1.testBit r.1 =
      (!(isFixed banned inM (0, r)) && decide ((f (0, r)).1.1 = 1)) :=
    fun f r => testBit_encodeMask _ r
  have hcol0_eq : ∀ r : Fin 5,
      isFixed banned inM (0, r) = ((banned 0).1.testBit r.1 || inM.1.testBit r.1) := by
    intro r; simp [isFixed]
  have h1val : (1 : Fin (L + 2)).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ L))
  let fInv (outM : Fin 32) (g : Fin 5 → Fin 5)
      (f' : (Fin (L + 1) × Fin 5) → (Fin (L + 1) × Fin 5)) :
      (Fin (L + 2) × Fin 5) → (Fin (L + 2) × Fin 5) := fun ⟨c, r⟩ =>
    if hc0 : c = 0 then
      if isFixed banned inM (0, r) then (0, r)
      else if outM.1.testBit r.1 then (1, r)
      else (0, g r)
    else
      if hc1 : c.1 = 1 ∧ outM.1.testBit r.1 = true then (0, r)
      else
        let q := f' (c.pred hc0, r)
        (q.1.succ, q.2)
  have hfInv0 : ∀ outM g f' r, fInv outM g f' (0, r) =
      if isFixed banned inM (0, r) then (0, r)
      else if outM.1.testBit r.1 then (1, r)
      else (0, g r) := by
    intro outM g f' r
    dsimp only [fInv]
    split_ifs <;> first | rfl | contradiction
  have hfInv_succ : ∀ outM g f' (c : Fin (L + 1)) r,
      fInv outM g f' (c.succ, r) =
        if c.succ.1 = 1 ∧ outM.1.testBit r.1 = true then (0, r)
        else let q := f' (c, r); (q.1.succ, q.2) := by
    intro outM g f' c r
    dsimp only [fInv]
    rw [dif_neg (Fin.succ_ne_zero c), Fin.pred_succ]
    split_ifs <;> rfl
  let e : { f // IsValidTiling banned inM f } ≃
      Σ outM : Fin 32,
        VertPair (banned 0) inM outM × { f' // IsValidTiling (banned ∘ Fin.succ) outM f' } :=
    { toFun := fun ⟨f, hf⟩ =>
        let outM := outFun f
        have hout_nf : ∀ r, outM.1.testBit r.1 = true → isFixed banned inM (0, r) = false := by
          intro r hr
          rw [hout_test] at hr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
          exact hr.1
        have hout_fst : ∀ r, outM.1.testBit r.1 = true → (f (0, r)).1.1 = 1 := by
          intro r hr
          rw [hout_test] at hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          exact hr.2
        have hout_eq : ∀ r, outM.1.testBit r.1 = true → f (0, r) = (1, r) := by
          intro r hr
          have hnf := hout_nf r hr
          have hfst := hout_fst r hr
          have hadj := (hf.2.2 (0, r) hnf).1
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · exfalso; have h1' := congrArg Fin.val h1; simp at h1'; omega
          · exact Prod.ext (Fin.ext (by simpa using hfst)) h2.symm
        have hout_back : ∀ r, outM.1.testBit r.1 = true → f (1, r) = (0, r) := by
          intro r hr
          have hnf := hout_nf r hr
          rw [← hout_eq r hr]
          exact (hf.2.2 (0, r) hnf).2
        have hb1_disj : ∀ r : Fin 5, ¬ (outM.1.testBit r.1 = true ∧ (banned 1).1.testBit r.1 = true) := by
          rintro r ⟨hr, hb1⟩
          have hnf := hout_nf r hr
          have hnf' := isValidTiling_target_nfixed hf hnf
          rw [hout_eq r hr] at hnf'
          have : (banned 1).1.testBit r.1 = false := by
            simp only [isFixed, Bool.or_eq_false_iff] at hnf'
            exact hnf'.1
          rw [hb1] at this
          exact absurd this (by decide)
        let g : Fin 5 → Fin 5 := fun r =>
          if ((banned 0).1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1) then r
          else (f (0, r)).2
        have hg_pair : VertPair (banned 0) inM outM := ⟨g, by
          refine ⟨fun r => ⟨hf.1 r, fun ⟨hb0, ho⟩ => ?_, fun ⟨hi0, ho⟩ => ?_⟩, ?_⟩
          · have hnf := hout_nf r ho
            rw [hcol0_eq, hb0] at hnf
            simp at hnf
          · have hnf := hout_nf r ho
            rw [hcol0_eq, hi0] at hnf
            simp at hnf
          refine ⟨fun r hr => by
            simp only [Bool.not_eq_false'] at hr
            dsimp only [g]; simp [hr],
            fun r hr => ?_⟩
          have hr' : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1) = false := by
            simpa using hr
          have hb0 : (banned 0).1.testBit r.1 = false := by
            simp only [Bool.or_eq_false_iff] at hr'; exact hr'.1.1
          have hi0 : inM.1.testBit r.1 = false := by
            simp only [Bool.or_eq_false_iff] at hr'; exact hr'.1.2
          have ho0 : outM.1.testBit r.1 = false := by
            simp only [Bool.or_eq_false_iff] at hr'; exact hr'.2
          have hnf0 : isFixed banned inM (0, r) = false := by
            rw [hcol0_eq, hb0, hi0]; rfl
          have hadj0 := (hf.2.2 (0, r) hnf0).1
          have hfst0 : (f (0, r)).1 = 0 := by
            rcases hadj0 with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
            · exact h1.symm
            · exfalso
              have hf1 : (f (0, r)).1.1 = 1 := by dsimp at h2; omega
              have : outM.1.testBit r.1 = true := by
                rw [hout_test, hnf0]; simp [hf1]
              rw [ho0] at this; exact absurd this (by decide)
            · exfalso; dsimp at h2; omega
          have hg_eq : g r = (f (0, r)).2 := by dsimp only [g]; rw [hr']; rfl
          have hnf_g : isFixed banned inM (0, g r) = false := by
            have heq : (0, g r) = f (0, r) := Prod.ext hfst0.symm hg_eq
            rw [heq]; exact isValidTiling_target_nfixed hf hnf0
          have ho_g : outM.1.testBit (g r).1 = false := by
            by_contra ho1
            have ho1' : outM.1.testBit (g r).1 = true := Bool.not_eq_false _ |>.mp ho1
            have hf_gr := hout_fst (g r) ho1'
            have hinv0 : f (0, g r) = (0, r) := by
              have heq : (0, g r) = f (0, r) := Prod.ext hfst0.symm hg_eq
              rw [heq]
              exact (hf.2.2 (0, r) hnf0).2
            rw [hinv0] at hf_gr
            simp at hf_gr
          have hr_g : ((banned 0).1.testBit (g r).1 || inM.1.testBit (g r).1 ||
              outM.1.testBit (g r).1) = false := by
            rw [← hcol0_eq, hnf_g, ho_g]; rfl
          refine ⟨?_, ?_⟩
          · rw [hg_eq]
            rcases hadj0 with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩
            · exact Or.inr h2
            · exact Or.inl h2
            · exfalso; have hf1 : (f (0, r)).1.1 = 1 := by dsimp at h2; omega
              have : outM.1.testBit r.1 = true := by rw [hout_test, hnf0]; simp [hf1]
              rw [ho0] at this; exact absurd this (by decide)
            · exfalso; dsimp at h2; omega
          · have hg_gr : g (g r) = (f (0, g r)).2 := by dsimp only [g]; rw [hr_g]; rfl
            rw [hg_gr, hg_eq]
            have hinv0 : f (0, (f (0, r)).2) = (0, r) := by
              have : (0, (f (0, r)).2) = f (0, r) := Prod.ext hfst0.symm rfl
              rw [this]; exact (hf.2.2 (0, r) hnf0).2
            exact congrArg Prod.snd hinv0⟩
        let f' : (Fin (L + 1) × Fin 5) → (Fin (L + 1) × Fin 5) := fun p =>
          if isFixed (banned ∘ Fin.succ) outM p then p
          else ⟨⟨(f (p.1.succ, p.2)).1.1 - 1, by have := (f (p.1.succ, p.2)).1.isLt; omega⟩,
                (f (p.1.succ, p.2)).2⟩
        have hf'_valid : IsValidTiling (banned ∘ Fin.succ) outM f' := by
          refine ⟨fun r ⟨hb1, ho⟩ => hb1_disj r ⟨ho, hb1⟩,
            fun p hp => by dsimp only [f']; rw [if_pos hp],
            fun p hp => ?_⟩
          have hp_big : isFixed banned inM (p.1.succ, p.2) = false := by
            simp only [isFixed, Function.comp_apply, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff] at hp ⊢
            refine ⟨hp.1, Or.inl (decide_eq_false (Fin.succ_ne_zero p.1))⟩
          have hfp_big := hf.2.2 (p.1.succ, p.2) hp_big
          have hfst_pos : 1 ≤ (f (p.1.succ, p.2)).1.1 := by
            by_contra h0
            have h0' : (f (p.1.succ, p.2)).1.1 = 0 := by omega
            rcases hfp_big.1 with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
            · have := congrArg Fin.val h1; simp at this; omega
            · dsimp at h1; simp [h0'] at h1
            · have hp0 : p.1.1 = 0 := by
                dsimp only at h1
                rw [h0', Fin.val_succ] at h1
                omega
              have hp0' : p.1 = 0 := Fin.ext hp0
              have hnf1 : isFixed banned inM (1, p.2) = false := by
                have hs : p.1.succ = 1 := by simp [hp0']
                rwa [← hs]
              have h10 : f (1, p.2) = (0, p.2) := by
                have hs : p.1.succ = 1 := by simp [hp0']
                exact Prod.ext (Fin.ext (by simp [← hs, h0'])) (by simpa [← hs] using h2.symm)
              have h01 : f (0, p.2) = (1, p.2) := by
                rw [← h10]
                exact (hf.2.2 (1, p.2) hnf1).2
              have hnf0 : isFixed banned inM (0, p.2) = false := by
                have hs : (0, p.2) = f (1, p.2) := h10.symm
                rw [hs]
                exact isValidTiling_target_nfixed hf hnf1
              have ho_true : outM.1.testBit p.2.1 = true := by
                rw [hout_test, hnf0, h01]
                simp
              simp only [isFixed, Function.comp_apply, hp0', decide_true, Bool.true_and,
                ho_true, Bool.or_true] at hp
              exact Bool.noConfusion hp
          have hfp_eq : f' p = ⟨⟨(f (p.1.succ, p.2)).1.1 - 1,
              by have := (f (p.1.succ, p.2)).1.isLt; omega⟩, (f (p.1.succ, p.2)).2⟩ := by
            dsimp only [f']; simp [hp]
          have hfp_succ : ((f' p).1.succ, (f' p).2) = f (p.1.succ, p.2) := by
            rw [hfp_eq]
            refine Prod.ext (Fin.ext ?_) rfl
            simp [Nat.sub_add_cancel hfst_pos]
          have hfp_nf : isFixed (banned ∘ Fin.succ) outM (f' p) = false := by
            by_contra hfix
            have hfix' : isFixed (banned ∘ Fin.succ) outM (f' p) = true :=
              Bool.not_eq_false _ |>.mp hfix
            simp only [isFixed, Function.comp_apply, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq] at hfix'
            rcases hfix' with hb | ⟨hf0, ho⟩
            · have hf_fix : isFixed banned inM (f (p.1.succ, p.2)) = true := by
                rw [← hfp_succ]
                simp [isFixed, hb]
              have hnf := isValidTiling_target_nfixed hf hp_big
              rw [hf_fix] at hnf; exact absurd hnf (by decide)
            · have hf_is1 : f (p.1.succ, p.2) = (1, (f' p).2) := by
                rw [← hfp_succ, hf0]; rfl
              have heq_p : (p.1.succ, p.2) = (0, (f' p).2) := by
                rw [← hfp_big.2, hf_is1]
                exact hout_back (f' p).2 ho
              have : p.1.succ.1 = 0 := congrArg (fun x => x.1.1) heq_p
              simp at this
          have hf'_def : ∀ q, f' q = if isFixed (banned ∘ Fin.succ) outM q then q
              else ⟨⟨(f (q.1.succ, q.2)).1.1 - 1,
                      by have := (f (q.1.succ, q.2)).1.isLt; omega⟩,
                    (f (q.1.succ, q.2)).2⟩ := fun _ => rfl
          refine ⟨?_, ?_⟩
          · have hfp1 : (f' p).1.1 = (f (p.1.succ, p.2)).1.1 - 1 := by rw [hfp_eq]
            rcases hfp_big.1 with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩
            · exact Or.inl ⟨Fin.ext (by
                have h1' := congrArg Fin.val h1
                rw [hfp_eq]
                simp only [Fin.val_succ] at h1' ⊢
                omega), by rw [hfp_eq]; exact h2⟩
            · exact Or.inr ⟨by rw [hfp_eq]; exact h2, Or.inl (by
                have h1' : (p.1.succ, p.2).1.1 + 1 = (f (p.1.succ, p.2)).1.1 := h1
                dsimp only at h1'
                rw [Fin.val_succ] at h1'
                omega)⟩
            · exact Or.inr ⟨by rw [hfp_eq]; exact h2, Or.inr (by
                have h1' : (f (p.1.succ, p.2)).1.1 + 1 = (p.1.succ, p.2).1.1 := h1
                dsimp only at h1'
                rw [Fin.val_succ] at h1'
                omega)⟩
          · rw [hf'_def (f' p), if_neg (by simp [hfp_nf])]
            refine Prod.ext (Fin.ext ?_) ?_
            · change (f ((f' p).1.succ, (f' p).2)).1.1 - 1 = p.1.1
              rw [hfp_succ, hfp_big.2]
              simp
            · change (f ((f' p).1.succ, (f' p).2)).2 = p.2
              rw [hfp_succ, hfp_big.2]
        ⟨outM, hg_pair, ⟨f', hf'_valid⟩⟩
      invFun := fun ⟨outM, ⟨g, hd, hg⟩, ⟨f', hf'⟩⟩ =>
        let f := fInv outM g f'
        ⟨f, by
          refine ⟨fun r => (hd r).1, fun ⟨c, r⟩ hfix => ?_, fun ⟨c, r⟩ hnf => ?_⟩
          · dsimp only [f, fInv]
            by_cases hc0 : c = 0
            · subst hc0; simp [hfix]
            · rw [dif_neg hc0]
              have hb : (banned c).1.testBit r.1 = true := by
                simp only [isFixed, decide_eq_false hc0, Bool.false_and, Bool.or_false] at hfix
                exact hfix
              have hc_pred : (c.pred hc0).succ = c := Fin.succ_pred c hc0
              have hc1_neg : ¬ (c.1 = 1 ∧ outM.1.testBit r.1 = true) := by
                rintro ⟨hc1, ho⟩
                have hc_eq1 : c = 1 := Fin.ext (by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                  exact hc1)
                subst hc_eq1
                exact hf'.1 r ⟨hb, ho⟩
              rw [dif_neg hc1_neg]
              have hfix' : isFixed (banned ∘ Fin.succ) outM (c.pred hc0, r) = true := by
                simp only [isFixed, Function.comp_apply, hc_pred, hb, Bool.true_or]
              rw [hf'.2.1 _ hfix']
              exact Prod.ext hc_pred rfl
          · by_cases hc0 : c = 0
            · subst hc0
              have hcol0 : ((banned 0).1.testBit r.1 || inM.1.testBit r.1) = false := by
                simpa [hcol0_eq] using hnf
              by_cases ho : outM.1.testBit r.1 = true
              · have hf0 : f (0, r) = (1, r) := by
                  dsimp only [f]; rw [hfInv0, if_neg (by simp [hnf]), if_pos ho]
                have hf1 : f (1, r) = (0, r) := by
                  dsimp only [f, fInv]
                  have h10 : (1 : Fin (L + 2)) ≠ 0 := by
                    intro h; have := congrArg Fin.val h
                    rw [h1val] at this; simp at this
                  rw [dif_neg h10, dif_pos ⟨h1val, ho⟩]
                refine ⟨?_, ?_⟩
                · rw [hf0]
                  exact Or.inr ⟨rfl, Or.inl (by change 0 + 1 = (1 : Fin (L + 2)).1; rw [h1val])⟩
                · rw [hf0, hf1]
              · have ho_f : outM.1.testBit r.1 = false := Bool.eq_false_iff.mpr ho
                have hav : (!( (banned 0).1.testBit r.1 || inM.1.testBit r.1 ||
                    outM.1.testBit r.1 )) = true := by
                  simp [hcol0, ho_f]
                have hf0 : f (0, r) = (0, g r) := by
                  dsimp only [f]
                  rw [hfInv0, if_neg (by simp [hnf]), if_neg (by simp [ho])]
                have hav_g : (!( (banned 0).1.testBit (g r).1 || inM.1.testBit (g r).1 ||
                    outM.1.testBit (g r).1 )) = true := by
                  by_contra hfalse
                  have hf_false : (!( (banned 0).1.testBit (g r).1 || inM.1.testBit (g r).1 ||
                      outM.1.testBit (g r).1 )) = false := Bool.eq_false_iff.mpr hfalse
                  have hgr_eq := hg.1 (g r) hf_false
                  rw [(hg.2 r hav).2] at hgr_eq
                  exact isVertInv_ne hg hav hgr_eq.symm
                have hnf_g : isFixed banned inM (0, g r) = false := by
                  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hav_g
                  rw [hcol0_eq, hav_g.1.1, hav_g.1.2]; rfl
                have ho_g : outM.1.testBit (g r).1 = false := by
                  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hav_g
                  exact hav_g.2
                have hf_g : f (0, g r) = (0, g (g r)) := by
                  dsimp only [f]
                  rw [hfInv0, if_neg (by simp [hnf_g]), if_neg (by simp [ho_g])]
                refine ⟨?_, ?_⟩
                · rw [hf0]; refine Or.inl ⟨rfl, ?_⟩
                  rcases (hg.2 r hav).1 with h | h
                  · exact Or.inr h
                  · exact Or.inl h
                · rw [hf0, hf_g, (hg.2 r hav).2]
            · have hb : (banned c).1.testBit r.1 = false := by
                simp only [isFixed, decide_eq_false hc0, Bool.false_and, Bool.or_false] at hnf
                exact hnf
              have hc_pred : (c.pred hc0).succ = c := Fin.succ_pred c hc0
              by_cases hc1 : c.1 = 1 ∧ outM.1.testBit r.1 = true
              · have hc_eq1 : c = 1 := Fin.ext (by rw [h1val]; exact hc1.1)
                subst hc_eq1
                have hf1 : f (1, r) = (0, r) := by
                  dsimp only [f, fInv]; rw [dif_neg hc0, dif_pos hc1]
                have hnf0 : isFixed banned inM (0, r) = false := by
                  have hdis := (hd r).2
                  have hb0 : (banned 0).1.testBit r.1 = false := by
                    by_contra h; exact hdis.1 ⟨Bool.not_eq_false _ |>.mp h, hc1.2⟩
                  have hi0 : inM.1.testBit r.1 = false := by
                    by_contra h; exact hdis.2 ⟨Bool.not_eq_false _ |>.mp h, hc1.2⟩
                  rw [hcol0_eq, hb0, hi0]; rfl
                have hf0 : f (0, r) = (1, r) := by
                  dsimp only [f]; rw [hfInv0, if_neg (by simp [hnf0]), if_pos hc1.2]
                refine ⟨?_, ?_⟩
                · rw [hf1]; exact Or.inr ⟨rfl, Or.inr (by change 0 + 1 = (1 : Fin (L + 2)).1; rw [h1val])⟩
                · rw [hf1, hf0]
              · have hnf' : isFixed (banned ∘ Fin.succ) outM (c.pred hc0, r) = false := by
                  simp only [isFixed, Function.comp_apply, hc_pred, hb, Bool.false_or,
                    Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_cases hp0 : c.pred hc0 = 0
                  · right
                    by_contra ho
                    have ho' : outM.1.testBit r.1 = true := Bool.not_eq_false _ |>.mp ho
                    have hc1' : c.1 = 1 := by
                      have := congrArg Fin.val hc_pred
                      rw [hp0] at this; simpa using this.symm
                    exact hc1 ⟨hc1', ho'⟩
                  · exact Or.inl hp0
                have hfc : f (c, r) = ((f' (c.pred hc0, r)).1.succ, (f' (c.pred hc0, r)).2) := by
                  dsimp only [f, fInv]; rw [dif_neg hc0, dif_neg hc1]
                have hfp' := hf'.2.2 (c.pred hc0, r) hnf'
                have hnf_fp' := isValidTiling_target_nfixed hf' hnf'
                have hsucc_ne0 : (f' (c.pred hc0, r)).1.succ ≠ 0 := Fin.succ_ne_zero _
                have hc1_fp : ¬ ((f' (c.pred hc0, r)).1.succ.1 = 1 ∧
                    outM.1.testBit (f' (c.pred hc0, r)).2.1 = true) := by
                  rintro ⟨hs1, ho⟩
                  have hfp0 : (f' (c.pred hc0, r)).1 = 0 := Fin.ext (by simp at hs1; omega)
                  have hfix_fp : isFixed (banned ∘ Fin.succ) outM (f' (c.pred hc0, r)) = true := by
                    simp [isFixed, hfp0, ho]
                  rw [hfix_fp] at hnf_fp'; exact absurd hnf_fp' (by decide)
                have hf_fc : f ((f' (c.pred hc0, r)).1.succ, (f' (c.pred hc0, r)).2) =
                    ((f' (f' (c.pred hc0, r))).1.succ, (f' (f' (c.pred hc0, r))).2) := by
                  dsimp only [f, fInv]
                  rw [dif_neg hsucc_ne0, dif_neg hc1_fp]
                  rfl
                refine ⟨?_, ?_⟩
                · rw [hfc]
                  have hc1' : (c.pred hc0).1 + 1 = c.1 := by
                    have h := congrArg Fin.val hc_pred
                    rw [Fin.val_succ] at h
                    exact h
                  rcases hfp'.1 with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩
                  · exact Or.inl ⟨hc_pred.symm.trans (congrArg Fin.succ h1), h2⟩
                  · exact Or.inr ⟨h2, Or.inl (by
                      have h1' : (c.pred hc0).1 + 1 = (f' (c.pred hc0, r)).1.1 := h1
                      have h2' : (f' (c.pred hc0, r)).1.succ.1 = (f' (c.pred hc0, r)).1.1 + 1 :=
                        Fin.val_succ _
                      dsimp only
                      omega)⟩
                  · exact Or.inr ⟨h2, Or.inr (by
                      have h1' : (f' (c.pred hc0, r)).1.1 + 1 = (c.pred hc0).1 := h1
                      have h2' : (f' (c.pred hc0, r)).1.succ.1 = (f' (c.pred hc0, r)).1.1 + 1 :=
                        Fin.val_succ _
                      dsimp only
                      omega)⟩
                · rw [hfc, hf_fc, hfp'.2]
                  exact Prod.ext hc_pred rfl⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext1; funext ⟨c, r⟩
        by_cases hc0 : c = 0
        · subst hc0
          let g0 : Fin 5 → Fin 5 := fun r =>
            if ((banned 0).1.testBit r.1 || inM.1.testBit r.1 ||
                (outFun f).1.testBit r.1) then r else (f (0, r)).2
          let f0' : (Fin (L + 1) × Fin 5) → (Fin (L + 1) × Fin 5) := fun p =>
            if isFixed (banned ∘ Fin.succ) (outFun f) p then p
            else ⟨⟨(f (p.1.succ, p.2)).1.1 - 1,
                    by have := (f (p.1.succ, p.2)).1.isLt; omega⟩,
                  (f (p.1.succ, p.2)).2⟩
          trans (fInv (outFun f) g0 f0' (0, r))
          · rfl
          trans (if isFixed banned inM (0, r) then (0, r)
              else if (outFun f).1.testBit r.1 then (1, r)
              else (0, g0 r))
          · exact hfInv0 (outFun f) g0 f0' r
          change _ = f (0, r)
          by_cases hfix : isFixed banned inM (0, r) = true
          · rw [if_pos hfix, hf.2.1 (0, r) hfix]
          · have hnf : isFixed banned inM (0, r) = false := Bool.eq_false_iff.mpr hfix
            rw [if_neg hfix]
            by_cases ho : (outFun f).1.testBit r.1 = true
            · rw [if_pos ho]
              rw [hout_test] at ho
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
              rcases (hf.2.2 (0, r) hnf).1 with ⟨h1, _⟩ | ⟨h2, _⟩
              · exfalso; have h1' := congrArg Fin.val h1; simp at h1'; omega
              · exact Prod.ext (Fin.ext (by simpa using ho.2.symm)) h2
            · rw [if_neg ho]
              have ho_f : (outFun f).1.testBit r.1 = false := Bool.eq_false_iff.mpr ho
              have hr_false : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 ||
                  (outFun f).1.testBit r.1) = false := by
                rw [← hcol0_eq, hnf, ho_f]; rfl
              dsimp only [g0]
              simp only [hr_false, Bool.false_eq_true, ↓reduceIte]
              have hfst : (f (0, r)).1 = 0 := by
                rcases (hf.2.2 (0, r) hnf).1 with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
                · exact h1.symm
                · exfalso
                  have h1' : (f (0, r)).1.1 = 1 := by dsimp at h2; omega
                  have : (outFun f).1.testBit r.1 = true := by rw [hout_test, hnf]; simp [h1']
                  rw [ho_f] at this; exact absurd this (by decide)
                · exfalso; dsimp at h2; omega
              exact Prod.ext hfst.symm rfl
        · dsimp only [fInv]
          rw [dif_neg hc0]
          have hc_pred : (c.pred hc0).succ = c := Fin.succ_pred c hc0
          by_cases hc1 : c.1 = 1 ∧ (outFun f).1.testBit r.1 = true
          · rw [dif_pos hc1]
            have h1c : c = 1 := Fin.ext (by simpa using hc1.1)
            subst h1c
            have ho := hc1.2
            rw [hout_test] at ho
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ho
            have hadj := (hf.2.2 (0, r) ho.1).1
            have hf0 : f (0, r) = (1, r) := by
              rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
              · exfalso; have h1' := congrArg Fin.val h1; simp at h1'; omega
              · exact Prod.ext (Fin.ext (by simpa using ho.2)) h2.symm
            rw [← hf0]
            exact (hf.2.2 (0, r) ho.1).2.symm
          · rw [dif_neg hc1]
            by_cases hfix' : isFixed (banned ∘ Fin.succ) (outFun f) (c.pred hc0, r) = true
            · simp only [isFixed, Function.comp_apply, hc_pred, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at hfix'
              rw [if_pos (by simpa [isFixed, hc_pred] using hfix')]
              rcases hfix' with hb | ⟨hp0, ho⟩
              · have hfix_big : isFixed banned inM (c, r) = true := by
                  simp [isFixed, hb]
                rw [hf.2.1 (c, r) hfix_big]
                exact Prod.ext hc_pred rfl
              · exfalso
                have hc1' : c.1 = 1 := by
                  have := congrArg Fin.val hc_pred
                  rw [hp0] at this; simpa using this.symm
                exact hc1 ⟨hc1', ho⟩
            · have hfix'b : isFixed (banned ∘ Fin.succ) (outFun f) (c.pred hc0, r) = false :=
                Bool.eq_false_iff.mpr (by simpa using hfix')
              rw [if_neg (by simp [hfix'b])]
              have hnf_big : isFixed banned inM (c, r) = false := by
                simp only [isFixed, Function.comp_apply, hc_pred, Bool.or_eq_false_iff,
                  Bool.and_eq_false_iff] at hfix'b
                simp [isFixed, hc0, hfix'b.1]
              have hfst_pos : 1 ≤ (f (c, r)).1.1 := by
                by_contra h0
                have h0' : (f (c, r)).1.1 = 0 := by omega
                rcases (hf.2.2 (c, r) hnf_big).1 with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
                · have := congrArg Fin.val h1; simp [h0'] at this; exact hc0 this
                · simp [h0'] at h1
                · have hc1' : c.1 = 1 := by simp [h0'] at h1; omega
                  have hc_eq1 : c = 1 := Fin.ext (by simpa using hc1')
                  subst hc_eq1
                  have hf10 : f (1, r) = (0, r) :=
                    Prod.ext (Fin.ext (by simpa using h0')) h2.symm
                  have hnf0 : isFixed banned inM (0, r) = false := by
                    rw [← hf10]; exact isValidTiling_target_nfixed hf hnf_big
                  have hf01 : f (0, r) = (1, r) := by
                    rw [← hf10]; exact (hf.2.2 (1, r) hnf_big).2
                  have ho_true : (outFun f).1.testBit r.1 = true := by
                    rw [hout_test, hnf0, hf01]; simp
                  exact hc1 ⟨by simp, ho_true⟩
              refine Prod.ext (Fin.ext ?_) ?_
              · change ((f ((c.pred hc0).succ, r)).1.1 - 1) + 1 = (f (c, r)).1.1
                rw [hc_pred, Nat.sub_add_cancel hfst_pos]
              · change (f ((c.pred hc0).succ, r)).2 = (f (c, r)).2
                rw [hc_pred]
      right_inv := fun ⟨outM, ⟨g, hd, hg⟩, ⟨f', hf'⟩⟩ => by
        have hout_eq : outFun (fInv outM g f') = outM := by
          have hbits : (fun r : Fin 5 =>
              !(isFixed banned inM (0, r)) && decide ((fInv outM g f' (0, r)).1.1 = 1)) =
              (fun r : Fin 5 => outM.1.testBit r.1) := by
            funext r
            rw [hfInv0]
            by_cases hfix : isFixed banned inM (0, r) = true
            · rw [if_pos hfix]
              have ho_f : outM.1.testBit r.1 = false := by
                by_contra ho
                have ho' : outM.1.testBit r.1 = true := Bool.not_eq_false _ |>.mp ho
                rw [hcol0_eq, Bool.or_eq_true] at hfix
                rcases hfix with hb0 | hi0
                · exact (hd r).2.1 ⟨hb0, ho'⟩
                · exact (hd r).2.2 ⟨hi0, ho'⟩
              simp [hfix, ho_f]
            · have hnf : isFixed banned inM (0, r) = false := Bool.eq_false_iff.mpr hfix
              rw [if_neg hfix]
              by_cases ho : outM.1.testBit r.1 = true
              · simp [hnf, ho]
              · simp [hnf, Bool.eq_false_iff.mpr ho]
          exact (congrArg encodeMask hbits).trans (encodeMask_decode outM)
        refine sigma_dp_eq hout_eq (funext fun r => ?_) (funext fun ⟨c, r⟩ => ?_)
        · dsimp only
          by_cases hr : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1) = true
          · have hr' : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 ||
                (outFun (fInv outM g f')).1.testBit r.1) = true := by
              simpa [hout_eq] using hr
            rw [if_pos hr', hg.1 r (by simp [hr])]
          · have hr0 : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 || outM.1.testBit r.1) = false :=
              Bool.eq_false_iff.mpr hr
            have hr' : ((banned 0).1.testBit r.1 || inM.1.testBit r.1 ||
                (outFun (fInv outM g f')).1.testBit r.1) = false := by
              simpa [hout_eq] using hr0
            rw [if_neg (by simp [hr'])]
            have hcol0_f : isFixed banned inM (0, r) = false := by
              simp only [Bool.or_eq_false_iff] at hr0
              rw [hcol0_eq, hr0.1.1, hr0.1.2]; rfl
            have ho_f : outM.1.testBit r.1 = false := by
              simp only [Bool.or_eq_false_iff] at hr0; exact hr0.2
            rw [hfInv0, if_neg (by simp [hcol0_f]), if_neg (by simp [ho_f])]
        · dsimp only
          have hfix_iff : isFixed (banned ∘ Fin.succ) (outFun (fInv outM g f')) (c, r) =
              isFixed (banned ∘ Fin.succ) outM (c, r) := by
            simp only [isFixed, Function.comp_apply, hout_eq]
          rw [hfix_iff]
          by_cases hfix : isFixed (banned ∘ Fin.succ) outM (c, r) = true
          · rw [if_pos hfix, hf'.2.1 (c, r) hfix]
          · have hnf : isFixed (banned ∘ Fin.succ) outM (c, r) = false := Bool.eq_false_iff.mpr hfix
            rw [if_neg hfix]
            have hc1 : ¬ (c.succ.1 = 1 ∧ outM.1.testBit r.1 = true) := by
              rintro ⟨hs1, ho⟩
              have hc0' : c = 0 := Fin.ext (by simp at hs1; omega)
              simp [isFixed, hc0', ho] at hnf
            refine Prod.ext (Fin.ext ?_) ?_
            · change (fInv outM g f' (c.succ, r)).1.1 - 1 = (f' (c, r)).1.1
              rw [hfInv_succ, if_neg hc1]
              simp
            · change (fInv outM g f' (c.succ, r)).2 = (f' (c, r)).2
              rw [hfInv_succ, if_neg hc1] }
  rw [dp, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun outM _ => ?_
  rw [Fintype.card_prod, card_vertPair, dp]

lemma dp_congr {L1 L2 : ℕ} (hL : L1 = L2)
    (b1 : Fin (L1 + 1) → Fin 32) (b2 : Fin (L2 + 1) → Fin 32)
    (hb : ∀ i : Fin (L1 + 1), b1 i = b2 (Fin.cast (congrArg (· + 1) hL) i))
    (inM : Fin 32) : dp L1 b1 inM = dp L2 b2 inM := by
  subst hL
  have hbeq : b1 = b2 := funext fun i => hb i
  subst hbeq
  rfl

def Amat (i j : Fin 32) : ℤ := vertFast 0 i.1 j.1
def Hmat (i j : Fin 32) : ℤ := vertFast 4 i.1 j.1

def mulVec32 (M : Fin 32 → Fin 32 → ℤ) (v : Fin 32 → ℤ) (i : Fin 32) : ℤ :=
  Finset.univ.sum fun j : Fin 32 => M i j * v j

def powMulVec32 (M : Fin 32 → Fin 32 → ℤ) : ℕ → (Fin 32 → ℤ) → (Fin 32 → ℤ)
  | 0, v => v
  | n + 1, v => mulVec32 M (powMulVec32 M n v)

lemma powMulVec32_succ_comm (M : Fin 32 → Fin 32 → ℤ) (m : ℕ) (v : Fin 32 → ℤ) :
    powMulVec32 M (m + 1) v = powMulVec32 M m (mulVec32 M v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulVec32 M (powMulVec32 M (m + 1) v) = mulVec32 M (powMulVec32 M m (mulVec32 M v))
      rw [ih]

def leftPad (L M : ℕ) (tail : Fin (M + 1) → Fin 32) : Fin (L + M + 1) → Fin 32 :=
  fun i => if h : i.1 < L then 0 else tail ⟨i.1 - L, by omega⟩

lemma dp_leftPad (L M : ℕ) (tail : Fin (M + 1) → Fin 32) (inM : Fin 32) :
    (dp (L + M) (leftPad L M tail) inM : ℤ) =
      powMulVec32 Amat L (fun j => (dp M tail j : ℤ)) inM := by
  induction L generalizing inM with
  | zero =>
      dsimp only [powMulVec32]
      exact congrArg Nat.cast
        (dp_congr (Nat.zero_add M) _ _ (fun i => by
          dsimp only [leftPad]
          rw [dif_neg (by omega)]
          congr 1) inM)
  | succ L ih =>
      have hL1 : L + 1 + M = (L + M) + 1 := by omega
      let tail1 : Fin (L + M + 2) → Fin 32 :=
        fun i => if i.1 = 0 then 0 else leftPad L M tail ⟨i.1 - 1, by omega⟩
      have hdp : dp (L + 1 + M) (leftPad (L + 1) M tail) inM =
          dp ((L + M) + 1) tail1 inM := by
        refine dp_congr hL1 _ _ (fun i => ?_) inM
        dsimp only [leftPad, tail1]
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp only [Fin.val_cast, hi0, ↓reduceIte]
          by_cases h1 : i.1 < L + 1
          · rw [dif_pos h1, dif_pos (by omega)]
          · rw [dif_neg h1, dif_neg (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
      rw [hdp, dp_succ]
      push_cast
      dsimp only [powMulVec32, mulVec32]
      refine Finset.sum_congr rfl fun outM _ => ?_
      have h0 : tail1 0 = 0 := by simp [tail1]
      have htail : tail1 ∘ Fin.succ = leftPad L M tail := by
        ext i
        simp [tail1, Fin.succ_ne_zero]
      rw [h0, htail, colWays_zero_eq]
      change vertFast 0 inM.1 outM.1 * (dp (L + M) (leftPad L M tail) outM : ℤ) =
        Amat inM outM * powMulVec32 Amat L (fun j => (dp M tail j : ℤ)) outM
      rw [ih outM, Amat]

def e32_0 : Fin 32 → ℤ := fun i => if i = 0 then 1 else 0

lemma dp_zero_zeros (inM : Fin 32) :
    (dp 0 (fun _ : Fin 1 => (0 : Fin 32)) inM : ℤ) = mulVec32 Amat e32_0 inM := by
  rw [dp_zero, colWays_zero_eq]
  dsimp only [mulVec32, e32_0, Amat]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

def centerBanned (n : ℕ) : Fin (2 * n + 1) → Fin 32 :=
  fun i => if i.1 = n then 4 else 0

lemma T_eq_dp (n : ℕ) : T n 2 = dp (2 * n) (centerBanned n) 0 := by
  classical
  rw [T, dp, ← Fintype.card_coe]
  refine Fintype.card_congr ⟨
    fun ⟨f, hf⟩ => ⟨f, by
      have hf' := Finset.mem_filter.mp hf |>.2
      refine ⟨fun r => by simp, fun p hp => ?_, fun p hp => ?_⟩
      · have hp_ctr : p = center n 2 := by
          obtain ⟨c, r⟩ := p
          dsimp only [isFixed, centerBanned] at hp ⊢
          have hp0 : (0 : Fin 32).1.testBit r.1 = false := by simp
          simp only [hp0, Bool.and_false, Bool.or_false] at hp
          by_cases hpn : c.1 = n
          · rw [if_pos hpn] at hp
            have hp2 : r = 2 := by
              fin_cases r <;> revert hp <;> decide
            exact Prod.ext (Fin.ext hpn) hp2
          · rw [if_neg hpn] at hp; simp at hp
        exact hp_ctr ▸ hf'.1
      · have hp_ne : p ≠ center n 2 := by
          intro h; rw [h] at hp
          dsimp only [isFixed, centerBanned, center] at hp
          have h42 : (4 : Fin 32).1.testBit 2 = true := by decide
          rw [if_pos rfl, h42, Bool.true_or] at hp
          exact Bool.noConfusion hp
        have hadj := hf'.2 p hp_ne
        refine ⟨?_, hadj.2⟩
        rcases hadj.1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩⟩,
    fun ⟨f, hf⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hctr : isFixed (centerBanned n) 0 (center n 2) = true := by
        dsimp only [isFixed, centerBanned, center]
        have h42 : (4 : Fin 32).1.testBit 2 = true := by decide
        rw [if_pos rfl, h42, Bool.true_or]
      refine ⟨hf.2.1 (center n 2) hctr, fun c hc => ?_⟩
      have hnf : isFixed (centerBanned n) 0 c = false := by
        obtain ⟨c1, c2⟩ := c
        dsimp only [isFixed, centerBanned]
        have hc0 : (0 : Fin 32).1.testBit c2.1 = false := by simp
        simp only [hc0, Bool.and_false, Bool.or_false]
        by_cases hcn : c1.1 = n
        · rw [if_pos hcn]
          have hc2 : c2 ≠ 2 := fun h => hc (Prod.ext (Fin.ext hcn) h)
          have hbit : (4 : Fin 32).1.testBit c2.1 = false := by
            fin_cases c2
            · decide
            · decide
            · exact absurd rfl hc2
            · decide
            · decide
          exact hbit
        · rw [if_neg hcn]; simp
      have hadj := hf.2.2 c hnf
      refine ⟨?_, hadj.2⟩
      rcases hadj.1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩⟩⟩,
    fun ⟨f, _⟩ => rfl,
    fun ⟨f, _⟩ => rfl⟩

lemma dp_centerBanned (n : ℕ) :
    (T n 2 : ℤ) =
      Finset.univ.sum fun i : Fin 32 =>
        powMulVec32 Amat n e32_0 i *
          Finset.univ.sum fun j : Fin 32 => Hmat i j * powMulVec32 Amat n e32_0 j := by
  have hsym : ∀ i j : Fin 32, Amat i j = Amat j i := by decide +kernel
  have hdot_step : ∀ u v : Fin 32 → ℤ,
      (Finset.univ.sum fun i : Fin 32 => mulVec32 Amat u i * v i) =
      Finset.univ.sum fun j : Fin 32 => u j * mulVec32 Amat v j := by
    intro u v
    simp only [mulVec32, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i j]; ring
  have hdot_pow : ∀ m : ℕ, ∀ u v : Fin 32 → ℤ,
      (Finset.univ.sum fun i : Fin 32 => u i * powMulVec32 Amat m v i) =
      Finset.univ.sum fun i : Fin 32 => powMulVec32 Amat m u i * v i := by
    intro m
    induction m with
    | zero => intro u v; rfl
    | succ m ih =>
        intro u v
        conv_lhs => dsimp only [powMulVec32]
        rw [← hdot_step u (powMulVec32 Amat m v), ih (mulVec32 Amat u) v,
          ← powMulVec32_succ_comm]
  rw [T_eq_dp]
  cases n with
  | zero =>
      rw [dp_congr (by omega : 2 * 0 = 0) (centerBanned 0) (fun _ => 4) (fun i => by simp [centerBanned]) 0,
        dp_zero, colWays_four_eq]
      dsimp only [powMulVec32, e32_0, Hmat]
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ 0) h
  | succ m =>
      let holeTail : Fin (m + 2) → Fin 32 := fun i => if i.1 = 0 then 4 else 0
      have hholeTail_eq : ∀ inM : Fin 32,
          (dp (m + 1) holeTail inM : ℤ) =
            mulVec32 Hmat (powMulVec32 Amat (m + 1) e32_0) inM := by
        intro inM
        rw [dp_succ, Finset.sum_congr rfl fun outM _ => by
          rw [show holeTail 0 = 4 by simp [holeTail],
              show holeTail ∘ Fin.succ = leftPad m 0 (fun _ : Fin 1 => 0) by
                ext i; simp [holeTail, leftPad, Fin.succ_ne_zero]]]
        push_cast
        dsimp only [mulVec32]
        refine Finset.sum_congr rfl fun outM _ => ?_
        rw [colWays_four_eq, Hmat]
        congr 1
        rw [powMulVec32_succ_comm Amat m e32_0]
        have hpad := dp_leftPad m 0 (fun _ : Fin 1 => (0 : Fin 32)) outM
        have hm0 : dp m (leftPad m 0 (fun _ : Fin 1 => (0 : Fin 32))) outM =
            dp (m + 0) (leftPad m 0 (fun _ : Fin 1 => (0 : Fin 32))) outM := rfl
        rw [hm0, hpad]
        exact congrFun (congrArg (powMulVec32 Amat m) (funext dp_zero_zeros)) outM
      have hcb_eq : (dp (2 * (m + 1)) (centerBanned (m + 1)) 0 : ℤ) =
          powMulVec32 Amat (m + 1) (fun j => (dp (m + 1) holeTail j : ℤ)) 0 := by
        have hcon := dp_congr (show 2 * (m + 1) = (m + 1) + (m + 1) by omega)
          (centerBanned (m + 1)) (leftPad (m + 1) (m + 1) holeTail) (fun i => by
            dsimp only [centerBanned, leftPad, holeTail]
            simp only [Fin.val_cast]
            by_cases h1 : i.1 < m + 1
            · rw [if_neg (by omega), dif_pos h1]
            · rw [dif_neg h1]
              by_cases h2 : i.1 = m + 1
              · rw [if_pos h2, if_pos (by omega)]
              · rw [if_neg h2, if_neg (by omega)]) 0
        rw [hcon, dp_leftPad]
      rw [hcb_eq]
      have he32 : ∀ v : Fin 32 → ℤ, v 0 = Finset.univ.sum fun i : Fin 32 => e32_0 i * v i := by
        intro v
        dsimp only [e32_0]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [he32 (powMulVec32 Amat (m + 1) (fun j => (dp (m + 1) holeTail j : ℤ))), hdot_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact hholeTail_eq i

end TransferDP

section KrylovAndPowerSeries

def Bmat (i : Fin 32) (j : Fin 4) : ℤ :=
  match j with
  | 0 => if i = 0 then 1 else 0
  | 1 => if i = 3 || i = 6 || i = 12 || i = 24 then 1 else 0
  | 2 => if i = 3 || i = 9 || i = 18 || i = 24 then 1 else 0
  | 3 => if i = 15 || i = 27 || i = 30 then 1 else 0

def Kmat : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 8 | 0, 1 => 10 | 0, 2 => 8 | 0, 3 => 3
  | 1, 0 => 2 | 1, 1 => 3  | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 2  | 2, 2 => 3 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 2  | 3, 2 => 2 | 3, 3 => 1

def Q4mat : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1
  | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2 | 1, 3 => 0
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 4 | 2, 3 => 0
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 0

lemma chk_AK : ∀ i : Fin 32, ∀ j : Fin 4,
    (Finset.univ.sum fun t : Fin 32 =>
      Amat i t * Finset.univ.sum fun s : Fin 32 => Amat t s * Bmat s j) =
      Finset.univ.sum fun r : Fin 4 => Bmat i r * Kmat r j := by
  decide +kernel

lemma chk_Q4 : ∀ i j : Fin 4,
    (Finset.univ.sum fun r : Fin 32 =>
      Bmat r i * Finset.univ.sum fun s : Fin 32 => Hmat r s * Bmat s j) =
      Q4mat i j := by
  decide +kernel

def mulVecB (v : Fin 4 → ℤ) (i : Fin 32) : ℤ :=
  Finset.univ.sum fun j : Fin 4 => Bmat i j * v j

def mulVec4 (M : Fin 4 → Fin 4 → ℤ) (v : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  Finset.univ.sum fun j : Fin 4 => M i j * v j

def powMulVec4 (M : Fin 4 → Fin 4 → ℤ) : ℕ → (Fin 4 → ℤ) → (Fin 4 → ℤ)
  | 0, v => v
  | n + 1, v => mulVec4 M (powMulVec4 M n v)

def e4_0 : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0

lemma mulVecB_e4_0 : mulVecB e4_0 = e32_0 := by
  ext i
  dsimp only [mulVecB, e4_0, e32_0]
  revert i
  decide

lemma powMulVec32_two_mul_B (k : ℕ) :
    powMulVec32 Amat (2 * k) e32_0 = mulVecB (powMulVec4 Kmat k e4_0) := by
  induction k with
  | zero => exact mulVecB_e4_0.symm
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      dsimp only [powMulVec32, powMulVec4]
      rw [ih]
      ext i
      dsimp only [mulVec32, mulVecB, mulVec4]
      calc Finset.univ.sum (fun t : Fin 32 =>
              Amat i t * Finset.univ.sum (fun s : Fin 32 =>
                Amat t s * Finset.univ.sum fun j : Fin 4 => Bmat s j * powMulVec4 Kmat k e4_0 j))
          = Finset.univ.sum (fun j : Fin 4 =>
              (Finset.univ.sum fun t : Fin 32 =>
                Amat i t * Finset.univ.sum fun s : Fin 32 => Amat t s * Bmat s j) *
                powMulVec4 Kmat k e4_0 j) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            have hstep : (Finset.univ.sum fun t : Fin 32 => Finset.univ.sum fun s : Fin 32 =>
                Finset.univ.sum fun j : Fin 4 =>
                  Amat i t * (Amat t s * (Bmat s j * powMulVec4 Kmat k e4_0 j))) =
                Finset.univ.sum fun j : Fin 4 => Finset.univ.sum fun t : Fin 32 =>
                  Finset.univ.sum fun s : Fin 32 =>
                    Amat i t * (Amat t s * Bmat s j) * powMulVec4 Kmat k e4_0 j := by
              trans (Finset.univ.sum fun t : Fin 32 => Finset.univ.sum fun j : Fin 4 =>
                  Finset.univ.sum fun s : Fin 32 =>
                    Amat i t * (Amat t s * (Bmat s j * powMulVec4 Kmat k e4_0 j)))
              · refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
                  Finset.sum_congr rfl fun s _ => by ring
            exact hstep
        _ = Finset.univ.sum (fun j : Fin 4 =>
              (Finset.univ.sum fun r : Fin 4 => Bmat i r * Kmat r j) * powMulVec4 Kmat k e4_0 j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [chk_AK i j]
        _ = Finset.univ.sum (fun r : Fin 4 =>
              Bmat i r * Finset.univ.sum fun j : Fin 4 => Kmat r j * powMulVec4 Kmat k e4_0 j) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

def pairL : Fin 10 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 1
  | 7 => 2 | 8 => 2 | 9 => 3

def pairR : Fin 10 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 1 | 5 => 2 | 6 => 3
  | 7 => 2 | 8 => 3 | 9 => 3

def pairIdx (a b : Fin 4) : Fin 10 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 7 | 2, 3 => 8
  | 3, 0 => 3 | 3, 1 => 6 | 3, 2 => 8 | 3, 3 => 9

def S2mat (r c : Fin 10) : ℤ :=
  Finset.univ.sum fun i : Fin 4 =>
    Finset.univ.sum fun j : Fin 4 =>
      if pairIdx i j = c then Kmat (pairL r) i * Kmat (pairR r) j else 0

def matMul10 (X Y : Fin 10 → Fin 10 → ℤ) (i j : Fin 10) : ℤ :=
  Finset.univ.sum fun k : Fin 10 => X i k * Y k j

def matPow10 : ℕ → Fin 10 → Fin 10 → ℤ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => matMul10 S2mat (matPow10 n) i j

def mulVec10 (M : Fin 10 → Fin 10 → ℤ) (v : Fin 10 → ℤ) (i : Fin 10) : ℤ :=
  Finset.univ.sum fun j : Fin 10 => M i j * v j

def lift4 (v : Fin 4 → ℤ) (p : Fin 10) : ℤ :=
  v (pairL p) * v (pairR p)

lemma lift4_pairIdx (v : Fin 4 → ℤ) (i j : Fin 4) :
    lift4 v (pairIdx i j) = v i * v j := by
  fin_cases i <;> fin_cases j <;> simp [lift4, pairIdx, pairL, pairR] <;> try ring

lemma lift4_mulVec4 (v : Fin 4 → ℤ) :
    lift4 (mulVec4 Kmat v) = mulVec10 S2mat (lift4 v) := by
  ext p
  dsimp only [lift4, mulVec4, mulVec10, S2mat]
  calc (Finset.univ.sum fun i : Fin 4 => Kmat (pairL p) i * v i) *
          (Finset.univ.sum fun j : Fin 4 => Kmat (pairR p) j * v j)
      = Finset.univ.sum (fun i : Fin 4 => Finset.univ.sum fun j : Fin 4 =>
          Kmat (pairL p) i * Kmat (pairR p) j * lift4 v (pairIdx i j)) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [lift4_pairIdx]; ring
    _ = Finset.univ.sum (fun i : Fin 4 => Finset.univ.sum fun j : Fin 4 =>
          Finset.univ.sum fun c : Fin 10 =>
            if pairIdx i j = c then (Kmat (pairL p) i * Kmat (pairR p) j) * lift4 v c else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    _ = Finset.univ.sum (fun c : Fin 10 =>
          (Finset.univ.sum fun i : Fin 4 => Finset.univ.sum fun j : Fin 4 =>
            if pairIdx i j = c then Kmat (pairL p) i * Kmat (pairR p) j else 0) * lift4 v c) := by
        have h1 : (Finset.univ.sum fun i : Fin 4 => Finset.univ.sum fun j : Fin 4 =>
            Finset.univ.sum fun c : Fin 10 =>
              if pairIdx i j = c then Kmat (pairL p) i * Kmat (pairR p) j * lift4 v c else 0) =
            Finset.univ.sum fun i : Fin 4 => Finset.univ.sum fun c : Fin 10 =>
              Finset.univ.sum fun j : Fin 4 =>
                if pairIdx i j = c then Kmat (pairL p) i * Kmat (pairR p) j * lift4 v c else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring

def w10 : Fin 10 → ℤ
  | 0 => 1 | 1 => 4 | 2 => 4 | 3 => 2
  | 4 => 2 | 5 => 4 | 6 => 0 | 7 => 4
  | 8 => 0 | 9 => 0

lemma sum_fin4 (f : Fin 4 → ℤ) :
    Finset.univ.sum f = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

lemma sum_fin10 (f : Fin 10 → ℤ) :
    Finset.univ.sum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [h]; simp [add_assoc]

lemma Q4_eq_w10_lift4 (v : Fin 4 → ℤ) :
    (Finset.univ.sum fun i : Fin 4 =>
      v i * Finset.univ.sum fun j : Fin 4 => Q4mat i j * v j) =
    Finset.univ.sum fun p : Fin 10 => w10 p * lift4 v p := by
  simp only [sum_fin4, sum_fin10, w10, lift4, pairL, pairR, Q4mat]
  ring

lemma lift4_e4_0 : lift4 e4_0 = fun p : Fin 10 => if p = 0 then 1 else 0 := by
  ext p
  revert p
  decide

lemma lift4_powMulVec4 (k : ℕ) :
    lift4 (powMulVec4 Kmat k e4_0) = fun p : Fin 10 => matPow10 k p 0 := by
  induction k with
  | zero =>
      rw [powMulVec4, lift4_e4_0]
      rfl
  | succ k ih =>
      dsimp only [powMulVec4]
      rw [lift4_mulVec4, ih]
      ext p
      rfl

lemma T_two_mul_eq_matPow10 (k : ℕ) :
    (T (2 * k) 2 : ℤ) = Finset.univ.sum fun p : Fin 10 => w10 p * matPow10 k p 0 := by
  rw [dp_centerBanned, powMulVec32_two_mul_B]
  let v := powMulVec4 Kmat k e4_0
  have hQ : (Finset.univ.sum fun i : Fin 32 =>
      mulVecB v i * Finset.univ.sum fun j : Fin 32 => Hmat i j * mulVecB v j) =
      Finset.univ.sum fun a : Fin 4 =>
        v a * Finset.univ.sum fun b : Fin 4 => Q4mat a b * v b := by
    dsimp only [mulVecB]
    calc Finset.univ.sum (fun i : Fin 32 =>
            (Finset.univ.sum fun a : Fin 4 => Bmat i a * v a) *
              Finset.univ.sum (fun j : Fin 32 =>
                Hmat i j * Finset.univ.sum (fun b : Fin 4 => Bmat j b * v b)))
        = Finset.univ.sum (fun a : Fin 4 => Finset.univ.sum fun b : Fin 4 =>
            v a * ((Finset.univ.sum fun i : Fin 32 =>
              Bmat i a * Finset.univ.sum fun j : Fin 32 => Hmat i j * Bmat j b) * v b)) := by
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hswap : (Finset.univ.sum fun i : Fin 32 => Finset.univ.sum fun j : Fin 32 =>
              Finset.univ.sum fun b : Fin 4 => (Bmat i a * v a) * (Hmat i j * (Bmat j b * v b))) =
              Finset.univ.sum fun i : Fin 32 => Finset.univ.sum fun b : Fin 4 =>
                Finset.univ.sum fun j : Fin 32 => (Bmat i a * v a) * (Hmat i j * (Bmat j b * v b)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = Finset.univ.sum (fun a : Fin 4 =>
            v a * Finset.univ.sum fun b : Fin 4 => Q4mat a b * v b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [chk_Q4 a b]
  rw [hQ, Q4_eq_w10_lift4]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lift4_powMulVec4]

def dCoeff (j : Fin 10) : ℤ :=
  match j.1 with
  | 0 => -1 | 1 => 192 | 2 => -5760 | 3 => 49283 | 4 => -147264
  | 5 => 147264 | 6 => -49283 | 7 => 5760 | 8 => -192 | _ => 1

def nCoeff (r : Fin 9) : ℤ :=
  match r.1 with
  | 0 => -1 | 1 => -4 | 2 => 543 | 3 => -6238 | 4 => 17032
  | 5 => -6238 | 6 => 543 | 7 => -4 | _ => -1

lemma chk_DS2 : ∀ i j : Fin 10,
    (Finset.univ.sum fun t : Fin 10 => dCoeff t * matPow10 t.1 i j) = 0 := by
  decide +kernel

lemma chk_base : ∀ r : Fin 9,
    (Finset.univ.sum fun j : Fin 10 =>
      if j.1 ≤ r.1 then
        (Finset.univ.sum fun p : Fin 10 => w10 p * matPow10 (r.1 - j.1) p 0) * dCoeff j
      else 0) = nCoeff r := by
  decide +kernel

lemma dCoeff_rev (j : Fin 10) :
    dCoeff ⟨9 - j.1, by omega⟩ = -dCoeff j := by
  revert j
  decide

lemma matMul10_assoc (A B C : Fin 10 → Fin 10 → ℤ) :
    matMul10 (matMul10 A B) C = matMul10 A (matMul10 B C) := by
  ext i j
  dsimp only [matMul10]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

lemma matPow10_add (m n : ℕ) :
    matPow10 (m + n) = matMul10 (matPow10 m) (matPow10 n) := by
  induction m with
  | zero =>
      ext i j
      dsimp only [matPow10, matMul10]
      rw [Nat.zero_add, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  | succ m ih =>
      rw [Nat.succ_add]
      dsimp only [matPow10]
      rw [ih, matMul10_assoc]

lemma T_recurrence (k : ℕ) :
    (Finset.univ.sum fun j : Fin 10 => dCoeff j * (T (2 * (k + j.1)) 2 : ℤ)) = 0 := by
  simp only [T_two_mul_eq_matPow10]
  calc Finset.univ.sum (fun j : Fin 10 =>
          dCoeff j * Finset.univ.sum fun p : Fin 10 => w10 p * matPow10 (k + j.1) p 0)
      = Finset.univ.sum (fun p : Fin 10 => w10 p *
          Finset.univ.sum fun s : Fin 10 => matPow10 k p s *
            Finset.univ.sum fun j : Fin 10 => dCoeff j * matPow10 j.1 s 0) := by
        simp only [matPow10_add, matMul10, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        simp only [chk_DS2, mul_zero, Finset.sum_const_zero]

lemma powerSeries_coeff_mul_X_pow (r j : ℕ) (φ : PowerSeries ℚ) :
    PowerSeries.coeff r (φ * PowerSeries.X ^ j) =
      if j ≤ r then PowerSeries.coeff (r - j) φ else 0 := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      cases r with
      | zero => simp [PowerSeries.coeff_zero_mul_X]
      | succ r =>
          rw [PowerSeries.coeff_succ_mul_X, ih r]
          split_ifs with h1 h2 h2
          · exact congrArg (fun n => PowerSeries.coeff n φ) (by omega)
          · omega
          · omega
          · rfl

end KrylovAndPowerSeries

end OEISA270668Proof

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270668.main := by
  open OEISA270668Proof in
  open OMA.S_oeis_a270668 in
  let F : PowerSeries ℚ := PowerSeries.mk fun k => (T (2 * k) 2 : ℚ)
  have hD : ((X - 1) * (X ^ 2 - 7 * X + 1) * (X ^ 2 - 23 * X + 1) *
      (X ^ 4 - 161 * X ^ 3 + 576 * X ^ 2 - 161 * X + 1) : PowerSeries ℚ) =
      Finset.univ.sum fun j : Fin 10 => C (dCoeff j : ℚ) * X ^ j.1 := by
    simp only [dCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
    simp only [map_ofNat]
    ring
  have hN : (-1 - 4 * X + 543 * X ^ 2 - 6238 * X ^ 3 + 17032 * X ^ 4 - 6238 * X ^ 5 +
      543 * X ^ 6 - 4 * X ^ 7 - X ^ 8 : PowerSeries ℚ) =
      Finset.univ.sum fun r : Fin 9 => C (nCoeff r : ℚ) * X ^ r.1 := by
    simp only [nCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
    simp only [map_ofNat]
    ring
  rw [hD, hN]
  refine PowerSeries.ext fun r => ?_
  rw [Finset.mul_sum, map_sum]
  have hL : (Finset.univ.sum fun j : Fin 10 =>
      (coeff r) (F * (C (dCoeff j : ℚ) * X ^ j.1))) =
      Finset.univ.sum fun j : Fin 10 =>
        if j.1 ≤ r then (T (2 * (r - j.1)) 2 : ℚ) * (dCoeff j : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show F * (C (dCoeff j : ℚ) * X ^ j.1) = (F * C (dCoeff j : ℚ)) * X ^ j.1 by ring,
      powerSeries_coeff_mul_X_pow]
    split_ifs
    · rw [coeff_mul_C, coeff_mk]
    · rfl
  have hR : (coeff r) (Finset.univ.sum fun k : Fin 9 => C (nCoeff k : ℚ) * X ^ k.1) =
      if hr : r < 9 then (nCoeff ⟨r, hr⟩ : ℚ) else 0 := by
    rw [map_sum]
    by_cases hr : r < 9
    · rw [dif_pos hr, Finset.sum_eq_single ⟨r, hr⟩]
      · rw [show C (nCoeff ⟨r, hr⟩ : ℚ) * X ^ r = X ^ r * C (nCoeff ⟨r, hr⟩ : ℚ) by ring,
          coeff_mul_C, coeff_X_pow, if_pos rfl, one_mul]
      · intro k _ hk
        rw [show C (nCoeff k : ℚ) * X ^ k.1 = X ^ k.1 * C (nCoeff k : ℚ) by ring,
          coeff_mul_C, coeff_X_pow, if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hr]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [show C (nCoeff k : ℚ) * X ^ k.1 = X ^ k.1 * C (nCoeff k : ℚ) by ring,
        coeff_mul_C, coeff_X_pow, if_neg (fun h => hr (by omega)), zero_mul]
  rw [hL, hR]
  by_cases hr : r < 9
  · rw [dif_pos hr]
    have hq := congrArg (Int.cast (R := ℚ)) (chk_base ⟨r, hr⟩)
    push_cast at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hT := congrArg (Int.cast (R := ℚ)) (T_two_mul_eq_matPow10 (r - j.1))
      push_cast at hT
      rw [hT]
    · rfl
  · rw [dif_neg hr]
    have hr9 : 9 ≤ r := Nat.le_of_not_lt hr
    have hle : ∀ j : Fin 10, j.1 ≤ r := fun j => le_trans (by omega : j.1 ≤ 9) hr9
    have hsum1 : (Finset.univ.sum fun j : Fin 10 =>
        if j.1 ≤ r then (T (2 * (r - j.1)) 2 : ℚ) * (dCoeff j : ℚ) else 0) =
        Finset.univ.sum fun j : Fin 10 => (T (2 * (r - j.1)) 2 : ℚ) * (dCoeff j : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => if_pos (hle j)
    rw [hsum1]
    have hrev : (Finset.univ.sum fun j : Fin 10 => (T (2 * (r - j.1)) 2 : ℚ) * (dCoeff j : ℚ)) =
        -(Finset.univ.sum fun j : Fin 10 =>
          (dCoeff j : ℚ) * (T (2 * ((r - 9) + j.1)) 2 : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun j : Fin 10 => ⟨9 - j.1, by omega⟩)
        (fun j : Fin 10 => ⟨9 - j.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun j _ => Fin.ext (by simp; omega)) (fun j _ => Fin.ext (by simp; omega))
        (fun j _ => ?_)
      have hj9 : r - j.1 = (r - 9) + (9 - j.1) := by omega
      rw [hj9, dCoeff_rev j]
      push_cast
      ring
    rw [hrev]
    have hrec := congrArg (Int.cast (R := ℚ)) (T_recurrence (r - 9))
    push_cast at hrec
    rw [hrec, neg_zero]

