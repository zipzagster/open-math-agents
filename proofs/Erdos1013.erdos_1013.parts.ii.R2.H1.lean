import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2

-- Credit: @Oceanswave
/-! Mycielski's theorem, vertex-critical strict monotonicity `h3 k + 1 ≤ h3 (k + 1)`, and
one-sided squeeze bridge (`Erdos1013.erdos_1013.parts.ii.R2.H1`). -/

open Filter
open scoped Classical

private lemma comap_cliqueFree {α β : Type*} (e : α ≃ β) {G : SimpleGraph β}
    (hG : G.CliqueFree 3) : (G.comap e).CliqueFree 3 := by
  intro s hs
  have hmap : G.IsNClique 3 (s.map e.toEmbedding) := by
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (congrArg e h)
    exact hs.1 ha hb hab
  exact hG (s.map e.toEmbedding) hmap

private lemma comap_colorable_iff {α β : Type*} (e : α ≃ β) (G : SimpleGraph β) (k : ℕ) :
    (G.comap e).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => c (e.symm v)) ?_⟩
    intro u v huv
    exact c.valid (by simpa [SimpleGraph.comap_adj] using huv)
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => c (e v)) ?_⟩
    intro u v huv
    exact c.valid huv

private lemma chromaticNumber_eq_nat_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : G.chromaticNumber = (k : ℕ∞) ↔ G.Colorable k ∧ ¬ G.Colorable (k - 1) := by
  constructor
  · intro h
    refine ⟨SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le, ?_⟩
    intro hcol
    have hle : G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    rw [h] at hle
    have : k ≤ k - 1 := by exact_mod_cast hle
    omega
  · rintro ⟨hcol, hncol⟩
    have hle : G.chromaticNumber ≤ (k : ℕ∞) := hcol.chromaticNumber_le
    have hne_top : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hm] at hle ⊢
    have hmk : m ≤ k := by exact_mod_cast hle
    have hgt : k - 1 < m := by
      by_contra hle'
      have h1 : m ≤ k - 1 := by omega
      have h2 : G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [← hm]; exact_mod_cast h1
      exact hncol (SimpleGraph.chromaticNumber_le_iff_colorable.mp h2)
    congr 1
    omega

private def mycielskiAdj {V : Type*} (G : SimpleGraph V) : (V ⊕ V ⊕ Unit) → (V ⊕ V ⊕ Unit) → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr (Sum.inl v) => G.Adj u v
  | Sum.inr (Sum.inl u), Sum.inl v => G.Adj u v
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

private def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj := mycielskiAdj G
  symm := ⟨by
    intro a b hab
    rcases a with u | (u | ⟨⟩) <;> rcases b with v | (v | ⟨⟩) <;>
      simp only [mycielskiAdj] at hab ⊢
    all_goals exact (G.adj_comm _ _).mp hab⟩
  loopless := ⟨by
    intro a ha
    rcases a with u | (u | ⟨⟩) <;> simp only [mycielskiAdj] at ha
    exact G.loopless.irrefl u ha⟩

private lemma mycielski_cliqueFree {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    (mycielski G).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have hab' : (mycielski G).Adj a b := hs.1 (by simp) (by simp) hab
  have hac' : (mycielski G).Adj a c := hs.1 (by simp) (by simp) hac
  have hbc' : (mycielski G).Adj b c := hs.1 (by simp) (by simp) hbc
  have htri : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w → False := by
    intro u v w huv huw hvw
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have huw_ne : u ≠ w := G.ne_of_adj huw
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    refine hG {u, v, w} ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huw
      · exact (G.adj_comm _ _).mp huv
      · exact (hxy rfl).elim
      · exact hvw
      · exact (G.adj_comm _ _).mp huw
      · exact (G.adj_comm _ _).mp hvw
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_pair hvw_ne]
  rcases a with u | (u | ⟨⟩) <;> rcases b with v | (v | ⟨⟩) <;> rcases c with w | (w | ⟨⟩) <;>
    simp only [mycielski, mycielskiAdj] at hab' hac' hbc' <;>
    first | exact hab'.elim | exact hac'.elim | exact hbc'.elim | exact htri u v w hab' hac' hbc'

private lemma mycielski_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (hcol : G.Colorable k) :
    (mycielski G).Colorable (k + 1) := by
  obtain ⟨c⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => match x with
      | Sum.inl u => (c u).castSucc
      | Sum.inr (Sum.inl u) => (c u).castSucc
      | Sum.inr (Sum.inr _) => Fin.last k) ?_⟩
  intro a b hab
  rcases a with u | (u | ⟨⟩) <;> rcases b with v | (v | ⟨⟩) <;>
    simp only [mycielski, mycielskiAdj] at hab ⊢ <;>
    first
      | exact hab.elim
      | exact (Fin.castSucc_injective k).ne (c.valid hab)
      | exact Fin.castSucc_ne_last (c u)
      | exact (Fin.castSucc_ne_last (c v)).symm

private lemma mycielski_not_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hncol : ¬ G.Colorable (k - 1)) : ¬ (mycielski G).Colorable k := by
  rintro ⟨f⟩
  let c0 : Fin k := f (Sum.inr (Sum.inr ()))
  have hshadow_ne : ∀ u : V, f (Sum.inr (Sum.inl u)) ≠ c0 := fun u =>
    f.valid (show (mycielski G).Adj (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr ())) by trivial)
  let g : V → Fin k := fun u => if f (Sum.inl u) = c0 then f (Sum.inr (Sum.inl u)) else f (Sum.inl u)
  have hg_ne : ∀ u : V, g u ≠ c0 := by
    intro u
    dsimp only [g]
    split_ifs with h
    · exact hshadow_ne u
    · exact h
  have hg_valid : ∀ {u v : V}, G.Adj u v → g u ≠ g v := by
    intro u v huv
    dsimp only [g]
    by_cases hu : f (Sum.inl u) = c0 <;> by_cases hv : f (Sum.inl v) = c0
    · exfalso
      have hadj : (mycielski G).Adj (Sum.inl u) (Sum.inl v) := huv
      exact f.valid hadj (hu.trans hv.symm)
    · rw [if_pos hu, if_neg hv]
      exact f.valid (show (mycielski G).Adj (Sum.inr (Sum.inl u)) (Sum.inl v) from huv)
    · rw [if_neg hu, if_pos hv]
      exact f.valid (show (mycielski G).Adj (Sum.inl u) (Sum.inr (Sum.inl v)) from huv)
    · rw [if_neg hu, if_neg hv]
      exact f.valid (show (mycielski G).Adj (Sum.inl u) (Sum.inl v) from huv)
  have hcard : Fintype.card {x : Fin k // x ≠ c0} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e : {x : Fin k // x ≠ c0} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard
  refine hncol ⟨SimpleGraph.Coloring.mk (fun u => e ⟨g u, hg_ne u⟩) ?_⟩
  intro u v huv heq
  have hsub := e.injective heq
  exact hg_valid huv (congrArg Subtype.val hsub)

private lemma exists_triangleFree_chromatic (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = (k : ℕ∞) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), ?_⟩
      exact_mod_cast SimpleGraph.chromaticNumber_bot (V := Fin 1)
    · obtain ⟨n, G, hcf, hchi⟩ := ih (by omega)
      obtain ⟨hcol, hncol⟩ := (chromaticNumber_eq_nat_iff G (by omega : 1 ≤ m)).mp hchi
      have hcard : Fintype.card (Fin n ⊕ Fin n ⊕ Unit) = 2 * n + 1 := by
        simp [Fintype.card_sum]
        omega
      let e : Fin (2 * n + 1) ≃ (Fin n ⊕ Fin n ⊕ Unit) := (Fintype.equivFinOfCardEq hcard).symm
      refine ⟨2 * n + 1, (mycielski G).comap e, comap_cliqueFree e (mycielski_cliqueFree hcf), ?_⟩
      rw [chromaticNumber_eq_nat_iff _ (by omega : 1 ≤ m + 1),
        comap_colorable_iff, comap_colorable_iff]
      refine ⟨mycielski_colorable hcol, ?_⟩
      simpa using mycielski_not_colorable hncol

private lemma h3_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Erdos1013.h3 k := by
  obtain ⟨n, G, hcf, hchi⟩ := exists_triangleFree_chromatic k hk
  have hne : {m : ℕ | ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧ H.chromaticNumber = (k : ℕ∞)}.Nonempty :=
    ⟨n, G, hcf, hchi⟩
  have hmem := Nat.sInf_mem hne
  by_contra h0
  have hz : Erdos1013.h3 k = 0 := by omega
  unfold Erdos1013.h3 at hz
  rw [hz] at hmem
  obtain ⟨H, _, hHchi⟩ := hmem
  have hbot : H.Colorable 0 :=
    ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) (fun {v} => v.elim0)⟩
  have hle : H.chromaticNumber ≤ (0 : ℕ∞) := hbot.chromaticNumber_le
  rw [hHchi] at hle
  have : k ≤ 0 := by exact_mod_cast hle
  omega

private lemma h3_strict_step {k : ℕ} (hk : 1 ≤ k) :
    Erdos1013.h3 k + 1 ≤ Erdos1013.h3 (k + 1) := by
  obtain ⟨n0, G0, hcf0, hchi0⟩ := exists_triangleFree_chromatic (k + 1) (by omega)
  have hne : {m : ℕ | ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧ H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)}.Nonempty :=
    ⟨n0, G0, hcf0, hchi0⟩
  set N : ℕ := Erdos1013.h3 (k + 1)
  have hN_pos : 1 ≤ N := h3_pos (by omega : 1 ≤ k + 1)
  have hmem : ∃ G : SimpleGraph (Fin N), G.CliqueFree 3 ∧ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) :=
    Nat.sInf_mem hne
  obtain ⟨G, hGcf, hGchi⟩ := hmem
  -- Delete vertex 0 from G to get G' on Fin (N - 1)
  let emb : Fin (N - 1) ↪ Fin N := ⟨fun i => ⟨i.1 + 1, by omega⟩, fun a b h => by
    ext; have hval := congrArg Fin.val h; dsimp only at hval; omega⟩
  let G' : SimpleGraph (Fin (N - 1)) := G.comap emb
  have hG'cf : G'.CliqueFree 3 := by
    intro s hs
    have hmap : G.IsNClique 3 (s.map emb) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (congrArg emb h)
      exact hs.1 ha hb hab
    exact hGcf (s.map emb) hmap
  have hG_col : G.Colorable (k + 1) :=
    ((chromaticNumber_eq_nat_iff G (by omega)).mp hGchi).1
  have hG_ncol : ¬ G.Colorable k :=
    ((chromaticNumber_eq_nat_iff G (by omega)).mp hGchi).2
  have hG'_col_le : G'.Colorable (k + 1) := by
    obtain ⟨c⟩ := hG_col
    exact ⟨SimpleGraph.Coloring.mk (fun v => c (emb v)) fun h => c.valid h⟩
  have hG'_ncol_k1 : ¬ G'.Colorable (k - 1) := by
    rintro ⟨c⟩
    -- Extend (k - 1)-coloring of G' to k-coloring of G by giving vertex 0 color k - 1
    refine hG_ncol ⟨SimpleGraph.Coloring.mk
      (fun v : Fin N =>
        if hv : v.1 = 0 then ⟨k - 1, by omega⟩
        else ⟨(c ⟨v.1 - 1, by omega⟩).1, by have := (c ⟨v.1 - 1, by omega⟩).2; omega⟩) ?_⟩
    intro u v huv
    by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
    · exfalso
      have heq : u = v := Fin.ext (hu.trans hv.symm)
      exact G.ne_of_adj huv heq
    · rw [dif_pos hu, dif_neg hv]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hlt := (c ⟨v.1 - 1, by omega⟩).2
      omega
    · rw [dif_neg hu, dif_pos hv]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hlt := (c ⟨u.1 - 1, by omega⟩).2
      omega
    · rw [dif_neg hu, dif_neg hv]
      intro heq
      have hval := congrArg Fin.val heq
      have hcu : c ⟨u.1 - 1, by omega⟩ = c ⟨v.1 - 1, by omega⟩ := Fin.ext hval
      have hadj' : G'.Adj ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩ := by
        show G.Adj ⟨(u.1 - 1) + 1, _⟩ ⟨(v.1 - 1) + 1, _⟩
        have hu' : (⟨(u.1 - 1) + 1, by omega⟩ : Fin N) = u := Fin.ext (by dsimp only; omega)
        have hv' : (⟨(v.1 - 1) + 1, by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
        rwa [hu', hv']
      exact c.valid hadj' hcu
  have hG'_col_k : G'.Colorable k := by
    by_contra hncol_k
    have hchi' : G'.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) :=
      (chromaticNumber_eq_nat_iff G' (by omega : 1 ≤ k + 1)).mpr ⟨hG'_col_le, hncol_k⟩
    have hle : N ≤ N - 1 := Erdos1013.h3_le G' hG'cf hchi'
    omega
  have hG'chi : G'.chromaticNumber = (k : ℕ∞) :=
    (chromaticNumber_eq_nat_iff G' hk).mpr ⟨hG'_col_k, hG'_ncol_k1⟩
  have hle : Erdos1013.h3 k ≤ N - 1 := Erdos1013.h3_le G' hG'cf hG'chi
  omega

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m : ℕ := max 1 (⌈2 / ε⌉₊ + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_lt : 1 / (m : ℝ) < ε := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2_nat : ⌈2 / ε⌉₊ + 1 ≤ m := le_max_right 1 _
    have h2' : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2_nat
    have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
    have h3 : 1 / ε < (m : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at h3
    rw [div_lt_iff₀ hm_pos]
    linarith
  obtain ⟨K, hK⟩ := h2 m hm1
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hpos : (0 : ℝ) < (Erdos1013.h3 k : ℝ) := by exact_mod_cast h3_pos hk1
  have hlo_nat : Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1) :=
    Nat.le_of_succ_le (h3_strict_step hk1)
  have hlo : 1 ≤ (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) := by
    rw [one_le_div hpos]
    exact_mod_cast hlo_nat
  have hhi_nat : m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k := hK k hkK
  have hhi_r : (m : ℝ) * (Erdos1013.h3 (k + 1) : ℝ) ≤ ((m : ℝ) + 1) * (Erdos1013.h3 k : ℝ) := by
    exact_mod_cast hhi_nat
  have hhi : (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) ≤ 1 + 1 / (m : ℝ) := by
    have h1 : (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) ≤ ((m : ℝ) + 1) / (m : ℝ) := by
      rw [div_le_div_iff₀ hpos hm_pos]
      linarith
    have h2' : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith
