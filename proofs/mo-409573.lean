import OMAStatements.S_mo_409573
import Mathlib

/-! Proof of the reflection identity for the logarithmic derivative of zeta.
From Lambda(1 - s) = Lambda(s), zeta = Lambda / Gammaℝ and Gammaℝ (s + 2) = Gammaℝ s * s / 2 / pi we get
(t - 2) (1 - t) zeta(t) zeta(3 - t) = 4 pi^2 zeta(t - 2) zeta(1 - t) for all t outside 0, 1, 2, 3;
differentiating this identity of functions on a neighbourhood of s and dividing gives the claim. -/

namespace OMA.P409573

open Complex

lemma prod_id (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (h3 : t ≠ 3) :
    (t - 2) * (1 - t) * (riemannZeta t * riemannZeta (3 - t)) =
      4 * (Real.pi : ℂ) ^ 2 * (riemannZeta (t - 2) * riemannZeta (1 - t)) := by
  have a0 : t - 2 ≠ 0 := sub_ne_zero.mpr h2
  have b0 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have c0 : 3 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [riemannZeta_def_of_ne_zero h0, riemannZeta_def_of_ne_zero c0,
    riemannZeta_def_of_ne_zero a0, riemannZeta_def_of_ne_zero b0,
    show (3 : ℂ) - t = 1 - (t - 2) by ring, completedRiemannZeta_one_sub,
    completedRiemannZeta_one_sub,
    show t = (t - 2) + 2 by ring, Gammaℝ_add_two a0,
    show 1 - (t - 2 + 2 - 2) = (1 - (t - 2 + 2)) + 2 by ring, Gammaℝ_add_two (by simpa using b0)]
  simp only [show t - 2 + 2 - 2 = t - 2 by ring]
  set A := Gammaℝ (t - 2)
  set B := Gammaℝ (1 - (t - 2 + 2))
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  have b0' : 1 - (t - 2 + 2) ≠ 0 := by simpa using b0
  field_simp
  ring

theorem sol (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ 2) (h3 : s ≠ 3)
    (hz0 : riemannZeta s ≠ 0) (hz1 : riemannZeta (s - 2) ≠ 0)
    (hz2 : riemannZeta (1 - s) ≠ 0) (hz3 : riemannZeta (3 - s) ≠ 0) :
    OMA.S_mo_409573.z s - OMA.S_mo_409573.z (s - 2) + OMA.S_mo_409573.z (1 - s)
      - OMA.S_mo_409573.z (3 - s) + 1 / (s - 1) + 1 / (s - 2) = 0 := by
  unfold OMA.S_mo_409573.z
  have a1 : s - 2 ≠ 1 := fun h => h3 (by linear_combination h)
  have b1 : 1 - s ≠ 1 := fun h => h0 (by linear_combination -h)
  have c1 : 3 - s ≠ 1 := fun h => h2 (by linear_combination -h)
  have dA := (differentiableAt_riemannZeta h1).hasDerivAt
  have dB := (differentiableAt_riemannZeta c1).hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub 3)
  have dC := (differentiableAt_riemannZeta a1).hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const 2)
  have dD := (differentiableAt_riemannZeta b1).hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub 1)
  have dP : HasDerivAt (fun t : ℂ => (t - 2) * (1 - t)) ((1 : ℂ) * (1 - s) + (s - 2) * (-1)) s :=
    ((hasDerivAt_id s).sub_const 2).mul ((hasDerivAt_id s).const_sub 1) |>.congr_deriv (by simp)
  have dF := dP.mul (dA.mul dB)
  have dG := (dC.mul dD).const_mul (4 * (Real.pi : ℂ) ^ 2)
  have hU : (fun t : ℂ => (t - 2) * (1 - t) * (riemannZeta t * riemannZeta (3 - t))) =ᶠ[nhds s]
      (fun t : ℂ => 4 * (Real.pi : ℂ) ^ 2 * (riemannZeta (t - 2) * riemannZeta (1 - t))) := by
    have : ∀ᶠ t in nhds s, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 :=
      (isOpen_ne.eventually_mem h0).and ((isOpen_ne.eventually_mem h1).and
        ((isOpen_ne.eventually_mem h2).and (isOpen_ne.eventually_mem h3)))
    filter_upwards [this] with t ht
    exact prod_id t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have hE := (dF.congr_of_eventuallyEq hU.symm).unique dG
  have hP := prod_id s h0 h1 h2 h3
  simp only [Pi.mul_apply, Function.comp, id] at hE
  have e1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e2 : s - 2 ≠ 0 := sub_ne_zero.mpr h2
  have e3 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination (-(riemannZeta (s - 2) * riemannZeta (1 - s))) * hE +
    (deriv riemannZeta (s - 2) * riemannZeta (1 - s) - riemannZeta (s - 2) * deriv riemannZeta (1 - s)) * hP

end OMA.P409573

theorem OMA.solution : type_of% @OMA.S_mo_409573.main :=
  OMA.P409573.sol
