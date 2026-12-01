import OMAStatements.S_arxiv_2312_09310

open OMA.S_arxiv_2312_09310 Filter
open scoped Topology ContDiff

private noncomputable def mu (x w : ℝ) := Real.smoothTransition (w * x - 1)
private noncomputable def H (_ x p : ℝ) := x * p + (x ^ 2 - p ^ 2) / 2

private lemma runExp (c : ℝ) (hc : 0 ≤ c) : Run H mu 1 (fun t => c * Real.exp t) (fun _ => -1) := by
  intro t _
  let s := c * Real.exp t
  have hs : -1 * s < 1 := by nlinarith [mul_nonneg hc (Real.exp_pos t).le]
  have hx : (fun y => mu y (-1)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hs)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)
  have hw : mu s =ᶠ[𝓝 (-1)] fun _ => (0 : ℝ) := by
    filter_upwards [((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const hs)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)
  have hg : gradient (H t s) 0 = s := by
    rw [gradient_eq_deriv']
    change deriv (fun p : ℝ => s * p + (s ^ 2 - p ^ 2) / 2) 0 = s
    simpa [Pi.add_def] using (((hasDerivAt_id (0 : ℝ)).const_mul s).add
      (((hasDerivAt_const (0 : ℝ) (s ^ 2)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).div_const 2)).deriv
  change HasDerivAt _ (gradient (H t s) (mu s (-1))) t ∧ _
  rw [hx.eq_of_nhds, hg]
  refine ⟨(Real.hasDerivAt_exp t).const_mul c, 0, by simpa using hasDerivAt_const t (-1 : ℝ), fun φ => ?_⟩
  dsimp only
  simp only [show c * Real.exp t = s from rfl, hx.fderiv_eq, hw.fderiv_eq]
  simp only [fderiv_const_apply, zero_apply, zero_add, one_mul, norm_zero]
  nlinarith [sq_nonneg ‖φ‖]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_09310.main) := by
  intro h
  have net (l : ℝ →L[ℝ] ℝ) : Neuron (fun x w => l (mu x w)) := by
    convert Neuron.scale (l 1) (Neuron.activation Real.smoothTransition Real.smoothTransition.contDiff
      (Neuron.add (Neuron.weight (.id ℝ ℝ) (Neuron.input (.id ℝ ℝ))) (Neuron.const (-1)))) using 1
    ext x w; rw [show mu x w = mu x w • (1 : ℝ) by simp, map_smul]; simp [mu, sub_eq_add_neg, mul_comm]
  obtain ⟨b, hb, hs⟩ := h ℝ ℝ ℝ (fun _ x u => x + u) (fun _ x u => (x ^ 2 + u ^ 2) / 2) H mu 1 zero_le_one
    (fun _ x p => ⟨⟨-p, by simp [H]; ring⟩, by rintro _ ⟨u, rfl⟩; simp only [Real.inner_apply, H]; nlinarith [sq_nonneg (u + p)]⟩)
    (fun _ => by unfold H; fun_prop) net 0 (-1) (by simpa using runExp 0 le_rfl) 1 one_pos
  have hc : 0 < b / 2 := half_pos hb
  obtain ⟨t, ht1, ht0⟩ := (((Real.tendsto_exp_atTop.const_mul_atTop hc).eventually_ge_atTop 1).and (eventually_ge_atTop (0 : ℝ))).exists
  have hl := hs _ _ (runExp _ hc.le) (by simp [Real.norm_eq_abs, abs_of_pos hb]; linarith) rfl t ht0
  simp [sub_zero, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos (Real.exp_pos t)] at hl
  linarith
