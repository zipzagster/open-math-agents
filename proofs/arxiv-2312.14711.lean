import OMAStatements.S_arxiv_2312_14711

open OMA.S_arxiv_2312_14711
universe u

private lemma incl {X A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (a : X → A →L[ℝ] ℝ) (b : X → B →L[ℝ] ℝ) (hb : Function.Injective (values b))
    (h : Set.range (values a) ⊆ Set.range (values b)) :
    ∃ T : A →L[ℝ] B, ∀ v, values b (T v) = values a v := by
  classical
  choose t ht using fun v => h ⟨v, rfl⟩
  have ev (v : A) (x : X) : b x (t v) = a x v := congrFun (ht v) x
  let L : A →ₗ[ℝ] B := ⟨⟨t, fun x y => hb (funext fun j => by simp [values, ev])⟩, fun c x => hb (funext fun j => by simp [values, ev])⟩
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun s x y hs hLs => hb (funext fun j => ?_)⟩, ht⟩
  have h1 := ((b j).continuous.tendsto y).comp hLs
  change Filter.Tendsto (fun n => b j (t (s n))) _ _ at h1
  simp only [ev] at h1
  exact (tendsto_nhds_unique h1 (((a j).continuous.tendsto x).comp hs)).trans (ev x j).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14711.main := by
  intro X E F _ _ _ _ _ _ _ e f i _ hf hi
  refine ⟨?_, fun ⟨H, h, hh, eh, hf', _⟩ => ?_⟩
  · rintro ⟨G, U, V, hVU⟩
    let K := V.ker; let M := Kᗮ
    have : CompleteSpace M := K.isClosed_orthogonal.completeSpace_coe
    let W : M →L[ℝ] F := V.comp M.subtypeL
    have hvw : Function.Injective W := fun x y hxy => Subtype.ext <| sub_eq_zero.mp <|
      (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ (by show V (x.1 - y.1) = 0; rw [map_sub]; exact sub_eq_zero.2 hxy) (M.sub_mem x.2 y.2)
    refine ⟨{carrier := M}, fun x => (f x).comp W, fun _ _ hx => hvw (hf hx), ?_,
      by rintro _ ⟨v, rfl⟩; exact ⟨W v, rfl⟩, ‖W‖, norm_nonneg W, fun x => by simpa [mul_comm] using (f x).opNorm_comp_le W⟩
    rintro _ ⟨v, rfl⟩
    refine ⟨M.orthogonalProjectionOnto (U v), ?_⟩
    have hk := M.sub_starProjection_mem_orthogonal (U v)
    change _ ∈ Kᗮᗮ at hk; rw [K.orthogonal_orthogonal] at hk
    change V (U v - M.starProjection (U v)) = 0 at hk
    have hv : V (M.starProjection (U v)) = V (U v) := (sub_eq_zero.mp (by rwa [map_sub] at hk)).symm
    change values f (V (M.starProjection (U v))) = values e v
    rw [hv, ← hi]
    exact congrArg (values f) (DFunLike.congr_fun hVU v)
  · obtain ⟨U, hU⟩ := incl e h hh eh
    obtain ⟨V, hV⟩ := incl h f hf hf'
    exact ⟨H, U, V, ContinuousLinearMap.ext fun v => hf ((hV (U v)).trans ((hU v).trans (hi v).symm))⟩
