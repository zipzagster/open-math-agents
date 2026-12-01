import OMAStatements.S_mo_268443
import Mathlib

namespace MO268443

def A1 : Matrix (Fin 14) (Fin 14) ℤ := !![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1; 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0; 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]

def B1 : Matrix (Fin 14) (Fin 14) ℤ := !![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1; 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

/-- Twice the Godsil–McKay switching matrix (switching set {0, 3, 5, 6}). -/
def P1 : Matrix (Fin 14) (Fin 14) ℤ := !![-1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

lemma hPA : P1 * A1 = B1 * P1 := by decide +kernel

lemma hPP : P1 * P1 = Matrix.diagonal (fun _ => (4 : ℤ)) := by decide +kernel

lemma hsymm : B1.IsSymm := by
  unfold Matrix.IsSymm; decide +kernel

lemma hm01 : B1.map (fun x => x * (x - 1)) = 0 := by decide +kernel

lemma h01 : ∀ i j, B1 i j = 0 ∨ B1 i j = 1 := by
  intro i j
  have h := congrFun (congrFun hm01 i) j
  simp only [Matrix.map_apply, Matrix.zero_apply, mul_eq_zero, sub_eq_zero] at h
  exact h

lemma hdiag : ∀ i, B1 i i = 0 := by decide +kernel

lemma twinsB : ∀ c, B1 0 c = B1 7 c := by decide +kernel

lemma noTwinsA : Function.Injective (fun i : Fin 14 => A1 i) := by decide +kernel

lemma charpoly_eq : B1.charpoly = A1.charpoly := by
  let f := Int.castRingHom ℚ
  let Q : Matrix (Fin 14) (Fin 14) ℚ := (1 / 2 : ℚ) • P1.map f
  have hQQ : Q * Q = 1 := by
    have h := congrArg (fun M => M.map f) hPP
    simp only [Matrix.map_mul] at h
    rw [Matrix.diagonal_map (map_zero f)] at h
    show (1 / 2 : ℚ) • P1.map f * ((1 / 2 : ℚ) • P1.map f) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [f] <;> norm_num
  have hQA : Q * A1.map f = B1.map f * Q := by
    have h := congrArg (fun M => M.map f) hPA
    simp only [Matrix.map_mul] at h
    show (1 / 2 : ℚ) • P1.map f * A1.map f = B1.map f * ((1 / 2 : ℚ) • P1.map f)
    rw [Matrix.smul_mul, Matrix.mul_smul, h]
  let u : (Matrix (Fin 14) (Fin 14) ℚ)ˣ := ⟨Q, Q, hQQ, hQQ⟩
  have h2 : (B1.map f).charpoly = (A1.map f).charpoly := by
    have hc := Matrix.charpoly_units_conj u (A1.map f)
    have hu : ((u : Matrix (Fin 14) (Fin 14) ℚ) * A1.map f * (u : Matrix (Fin 14) (Fin 14) ℚ)⁻¹)
        = B1.map f := by
      show Q * A1.map f * Q⁻¹ = B1.map f
      rw [Matrix.inv_eq_left_inv hQQ, hQA, Matrix.mul_assoc, hQQ, Matrix.mul_one]
    rw [hu] at hc
    exact hc
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at h2
  exact Polynomial.map_injective f (RingHom.injective_int f) h2

theorem sol : type_of% @OMA.S_mo_268443.main := by
  intro A
  have hA : A = A1 := by decide +kernel
  rw [hA]
  refine ⟨B1, hsymm, h01, hdiag, charpoly_eq, ?_⟩
  rintro ⟨σ, hσ⟩
  have h07 : σ.symm 0 = σ.symm 7 := by
    apply noTwinsA
    funext j
    show A1 (σ.symm 0) j = A1 (σ.symm 7) j
    rw [← hσ, ← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact twinsB _
  exact absurd (σ.symm.injective h07) (by decide)

end MO268443

theorem OMA.solution : type_of% @OMA.S_mo_268443.main := MO268443.sol
