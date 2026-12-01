import OMAStatements.S_mo_355567

open OMA.S_mo_355567
open scoped InnerProductSpace

private noncomputable def normalized {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : V) (hx : x ≠ 0) : Sphere V :=
  ⟨‖x‖⁻¹ • x, by
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩

private noncomputable def radial {X Y : Type} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] (f : Sphere X → Sphere Y) (x : X) : Y := by
  classical
  exact if hx : x = 0 then 0 else ‖x‖ • (f (normalized x hx)).val

theorem OMA.solution : type_of% @OMA.S_mo_355567.main := by
  intro X Y _ _ _ _ f hf hs
  have norm_radial (x : X) : ‖radial f x‖ = ‖x‖ := by
    classical
    by_cases hx : x = 0
    · simp [radial,hx]
    · rw [radial, dif_neg hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
        (f (normalized x hx)).property, mul_one]
  have inner_sphere (u v : Sphere X) :
      ⟪(f u).val,(f v).val⟫_ℝ = ⟪u.val,v.val⟫_ℝ := by
    have hd := hf.dist_eq u v
    change dist (f u).val (f v).val = dist u.val v.val at hd
    rw [dist_eq_norm, dist_eq_norm] at hd
    have h₁ := norm_sub_sq_real (f u).val (f v).val
    have h₂ := norm_sub_sq_real u.val v.val
    rw [(f u).property, (f v).property, hd] at h₁
    rw [u.property, v.property] at h₂
    linarith
  have inner_radial (x y : X) : ⟪radial f x,radial f y⟫_ℝ = ⟪x,y⟫_ℝ := by
    classical
    by_cases hx : x = 0
    · simp [radial,hx]
    by_cases hy : y = 0
    · simp [radial,hy]
    have hnx := norm_ne_zero_iff.mpr hx
    have hny := norm_ne_zero_iff.mpr hy
    simp only [radial, dif_neg hx, dif_neg hy, real_inner_smul_left, real_inner_smul_right,
      inner_sphere, normalized]
    field_simp [hnx,hny]
  refine ⟨radial f, Isometry.of_dist_eq fun x y => ?_, ?_, ?_⟩
  · rw [dist_eq_norm,dist_eq_norm]
    have h₁ := norm_sub_sq_real (radial f x) (radial f y)
    rw [norm_radial, norm_radial, inner_radial] at h₁
    have he : ‖radial f x - radial f y‖^2 = ‖x-y‖^2 := h₁.trans (norm_sub_sq_real x y).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · linarith [norm_nonneg (radial f x-radial f y),norm_nonneg (x-y)]
  · intro y
    classical
    by_cases hy : y = 0
    · exact ⟨0, by simp [radial,hy]⟩
    have hny := norm_ne_zero_iff.mpr hy
    obtain ⟨u,hu⟩ := hs (normalized y hy)
    let x : X := ‖y‖ • u.val
    have hn : ‖x‖ = ‖y‖ := by
      simp [x, norm_smul, u.property]
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn ▸ hny)
    have hu' : normalized x hx = u := by
      apply Subtype.ext
      change ‖x‖⁻¹ • x = u.val
      rw [hn, show x = ‖y‖ • u.val from rfl, smul_smul, inv_mul_cancel₀ hny, one_smul]
    refine ⟨x,?_⟩
    rw [radial, dif_neg hx, hu',hu,hn]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul,mul_inv_cancel₀ hny,one_smul]
  · intro u
    classical
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property]; norm_num)
    have hnormalized : normalized u.val hu = u := by
      apply Subtype.ext
      change ‖u.val‖⁻¹ • u.val = u.val
      simp [u.property]
    rw [radial, dif_neg hu, hnormalized, u.property, one_smul]