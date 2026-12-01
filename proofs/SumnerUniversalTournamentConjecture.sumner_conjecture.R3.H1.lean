import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R3

/-! Redei: inserting vertices one at a time (in front if x -> head, else recursively after the head) gives a duplicate-free directed path of any length k <= card V; take k = n <= 2n-2 and send u to the entry at position f u. -/

theorem OMA.redei_ins {V : Type} (G : Digraph V) (hG : G.IsTournament) (x : V) :
    ∀ L : List V, x ∉ L → L.IsChain G.Adj →
      ∃ M : List V, M.Perm (x :: L) ∧ M.IsChain G.Adj ∧ ∀ h ∈ M.head?, h = x ∨ h ∈ L.head?
  | [], _, _ => ⟨[x], List.Perm.refl _, by simp, by simp⟩
  | p :: L, hx, hc => by
    by_cases hxp : G.Adj x p
    · exact ⟨x :: p :: L, List.Perm.refl _, List.isChain_cons_cons.2 ⟨hxp, hc⟩, by simp⟩
    · have hne : x ≠ p := fun h => hx (h ▸ List.mem_cons_self ..)
      have hpx : G.Adj p x := by
        have := hG.2 p x (Ne.symm hne)
        tauto
      obtain ⟨M, hM, hMc, hMh⟩ := OMA.redei_ins G hG x L
        (fun h => hx (List.mem_cons_of_mem _ h)) (List.isChain_cons.1 hc).2
      refine ⟨p :: M, (List.Perm.cons p hM).trans (List.Perm.swap x p L), ?_, by simp⟩
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hMc⟩
      rcases hMh y hy with rfl | hy'
      · exact hpx
      · exact (List.isChain_cons.1 hc).1 y hy'

theorem OMA.redei_path {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    (hG : G.IsTournament) :
    ∀ k : ℕ, k ≤ Fintype.card V → ∃ L : List V, L.Nodup ∧ L.length = k ∧ L.IsChain G.Adj := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hlen, hc⟩ := ih (by omega)
    have hex : ∃ x, x ∉ L := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 (fun x => by simp [hcon x])
      have := List.toFinset_card_of_nodup hL
      rw [huniv, Finset.card_univ] at this
      omega
    obtain ⟨x, hx⟩ := hex
    obtain ⟨M, hM, hMc, -⟩ := OMA.redei_ins G hG x L hx hc
    refine ⟨M, hM.nodup_iff.2 (List.nodup_cons.2 ⟨hx, hL⟩), ?_, hMc⟩
    rw [hM.length_eq]
    simp [hlen]

theorem OMA.chain_getElem {V : Type} (R : V → V → Prop) :
    ∀ (L : List V), L.IsChain R → ∀ (i : ℕ) (h : i + 1 < L.length), R L[i] L[i+1]
  | [], _, i, h => by simp at h
  | [_], _, i, h => by simp at h
  | a :: b :: L, hc, i, h => by
    rw [List.isChain_cons_cons] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := OMA.chain_getElem R (b :: L) hc.2 i (by simp at h ⊢; omega)
      simpa using this

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3.H1 := by
  intro n hn W _ _ D _ hW _ hf V _ _ G _ hV hG
  obtain ⟨f, hfD⟩ := hf
  obtain ⟨L, hL, hlen, hc⟩ := OMA.redei_path G hG n (by omega)
  have hlt : ∀ u : W, (f u : ℕ) < L.length := fun u => by rw [hlen]; exact (f u).isLt
  let φ : D →g G :=
    { toFun := fun u => L[(f u : ℕ)]'(hlt u)
      map_adj' := by
        intro u v huv
        have h1 := (hfD u v).1 huv
        have h2 : (f u : ℕ) + 1 < L.length := by rw [← h1]; exact hlt v
        have := OMA.chain_getElem G.Adj L hc (f u) h2
        simp only [h1]
        exact this }
  refine ⟨φ, ?_⟩
  intro u v huv
  have huv' : L[(f u : ℕ)]'(hlt u) = L[(f v : ℕ)]'(hlt v) := huv
  have := (List.Nodup.getElem_inj_iff hL).1 huv'
  exact f.injective (Fin.ext this)
