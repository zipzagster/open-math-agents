import OMAStatements.S_mo_405126

/-!
# Proof of MathOverflow 405126

We prove that for any nilpotent linear endomorphism `T` of a finite `F`-vector space `V` and
any `q ≠ 0` in `F`, there exists a linear automorphism `P : V ≃ₗ[F] V` satisfying
`T (P v) = q • P (T v)` for all `v : V`. Proceeding by induction on the nilpotency index `k`
(`T ^ k = 0`), we lift an automorphism `P_W` on `W = range T` via a complement `U` of `W ⊓ ker T`
in `ker T`, a complement `R` of `W ⊔ ker T` in `V`, and a linear right inverse of `T : V → W`.
Pulling `P` back through `Matrix.toLin'.symm` produces an invertible matrix conjugating `A` to
`q • A`, so right-multiplication bijects `{B // A * B = B * A}` onto `{B // A * B = q • (B * A)}`.
-/

namespace OMA.MO405126Proof

open OMA.S_mo_405126

private lemma exists_conj_equiv {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (k : ℕ) (T : Module.End F V) (hk : T ^ k = 0) (q : F) (hq : q ≠ 0) :
    ∃ P : V ≃ₗ[F] V, ∀ v : V, T (P v) = q • P (T v) := by
  induction k generalizing V with
  | zero =>
    refine ⟨LinearEquiv.refl F V, fun v => ?_⟩
    have hv0 : v = 0 := by
      have h10 : (1 : Module.End F V) = 0 := by simpa using hk
      calc
        v = (1 : Module.End F V) v := rfl
        _ = (0 : Module.End F V) v := by rw [h10]
        _ = 0 := rfl
    subst hv0
    simp
  | succ k ih =>
    let W : Submodule F V := LinearMap.range T
    let TW : Module.End F W :=
      LinearMap.codRestrict W (T.comp W.subtype) fun w => LinearMap.mem_range_self T w.1
    have hTW_val : ∀ (m : ℕ) (w : W), ((TW ^ m) w).1 = (T ^ m) w.1 := by
      intro m w
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ']
        change (TW ((TW ^ m) w)).1 = T ((T ^ m) w.1)
        dsimp only [TW, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        exact congrArg T ihm
    have hTWk : TW ^ k = 0 := by
      ext w
      rcases w with ⟨_, v, rfl⟩
      change ((TW ^ k) ⟨T v, LinearMap.mem_range_self T v⟩).1 = 0
      rw [hTW_val k ⟨T v, LinearMap.mem_range_self T v⟩]
      have hk1 : (T ^ (k + 1)) v = 0 := by rw [hk]; rfl
      simpa [pow_succ] using hk1
    obtain ⟨PW, hPW⟩ := ih TW hTWk
    let K : Submodule F V := LinearMap.ker T
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl ((W ⊓ K).comap K.subtype)
    let U : Submodule F V := U'.map K.subtype
    have hU_le_K : U ≤ K := by
      intro x hx
      rcases Submodule.mem_map.1 hx with ⟨y, _, rfl⟩
      exact y.2
    have hWU_disj : Disjoint W U := by
      rw [Submodule.disjoint_def]
      intro x hxW hxU
      rcases Submodule.mem_map.1 hxU with ⟨y, hyU', rfl⟩
      have hyWK : y ∈ (W ⊓ K).comap K.subtype := ⟨hxW, y.2⟩
      have hy0 : y = 0 := Submodule.disjoint_def.1 hU'.disjoint y hyWK hyU'
      simp [hy0]
    let WK : Submodule F V := W ⊔ K
    have hWK_eq : WK = W ⊔ U := by
      refine le_antisymm ?_ (sup_le le_sup_left (hU_le_K.trans le_sup_right))
      refine sup_le le_sup_left fun x hxK => ?_
      have hsum : (⟨x, hxK⟩ : K) ∈ ((W ⊓ K).comap K.subtype) ⊔ U' := by
        rw [hU'.codisjoint.eq_top]
        trivial
      rcases Submodule.mem_sup.1 hsum with ⟨a, ha, b, hb, hab⟩
      have hax : x = a.1 + b.1 := congrArg Subtype.val hab.symm
      rw [hax]
      exact Submodule.add_mem_sup ha.1 (Submodule.mem_map.2 ⟨b, hb, rfl⟩)
    let W_in : Submodule F WK := W.comap WK.subtype
    let U_in : Submodule F WK := U.comap WK.subtype
    have hWU_in : IsCompl W_in U_in := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxW hxU
        apply Subtype.ext
        exact Submodule.disjoint_def.1 hWU_disj x.1 hxW hxU
      · rw [codisjoint_iff_le_sup]
        intro x _
        have hx : x.1 ∈ W ⊔ U := by rw [← hWK_eq]; exact x.2
        rcases Submodule.mem_sup.1 hx with ⟨w, hw, u, hu, hwu⟩
        have hwK : w ∈ WK := Submodule.mem_sup_left hw
        have huK : u ∈ WK := hWK_eq ▸ Submodule.mem_sup_right hu
        refine Submodule.mem_sup.2 ⟨⟨w, hwK⟩, hw, ⟨u, huK⟩, hu, Subtype.ext hwu⟩
    let eWU : (↥W_in × ↥U_in) ≃ₗ[F] ↥WK := Submodule.prodEquivOfIsCompl W_in U_in hWU_in
    let eW : ↥W ≃ₗ[F] ↥W_in :=
      { toFun := fun w => ⟨⟨w.1, Submodule.mem_sup_left w.2⟩, w.2⟩
        invFun := fun w => ⟨w.1.1, w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eU : ↥U ≃ₗ[F] ↥U_in :=
      { toFun := fun u => ⟨⟨u.1, hWK_eq ▸ Submodule.mem_sup_right u.2⟩, u.2⟩
        invFun := fun u => ⟨u.1.1, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let PWK_prod : (↥W_in × ↥U_in) →ₗ[F] (↥W_in × ↥U_in) :=
      LinearMap.prod
        ((eW.toLinearMap.comp PW.toLinearMap).comp
          (eW.symm.toLinearMap.comp (LinearMap.fst F ↥W_in ↥U_in)))
        (eU.toLinearMap.comp (eU.symm.toLinearMap.comp (LinearMap.snd F ↥W_in ↥U_in)))
    let PWK : ↥WK →ₗ[F] ↥WK := eWU.toLinearMap.comp (PWK_prod.comp eWU.symm.toLinearMap)
    have hPWK_W : ∀ w : ↥W, (PWK ⟨w.1, Submodule.mem_sup_left w.2⟩).1 = (PW w).1 := by
      intro w
      have harg : (⟨w.1, Submodule.mem_sup_left w.2⟩ : ↥WK) = eWU (eW w, 0) := by
        apply Subtype.ext
        change w.1 = w.1 + 0
        exact (add_zero w.1).symm
      change (eWU (PWK_prod (eWU.symm ⟨w.1, Submodule.mem_sup_left w.2⟩))).1 = (PW w).1
      rw [harg, eWU.symm_apply_apply]
      change (PW w).1 + 0 = (PW w).1
      exact add_zero _
    have hPWK_U : ∀ u : ↥U, (PWK ⟨u.1, hWK_eq ▸ Submodule.mem_sup_right u.2⟩).1 = u.1 := by
      intro u
      have harg : (⟨u.1, hWK_eq ▸ Submodule.mem_sup_right u.2⟩ : ↥WK) = eWU (0, eU u) := by
        apply Subtype.ext
        change u.1 = 0 + u.1
        exact (zero_add u.1).symm
      change (eWU (PWK_prod (eWU.symm ⟨u.1, hWK_eq ▸ Submodule.mem_sup_right u.2⟩))).1 = u.1
      rw [harg, eWU.symm_apply_apply]
      change (eW (PW (eW.symm 0))).1 + (eU (eU.symm (eU u))).1 = u.1
      rw [map_zero, map_zero, map_zero, eU.apply_symm_apply]
      change (0 : V) + u.1 = u.1
      exact zero_add _
    obtain ⟨S, hKS⟩ := Submodule.exists_isCompl K
    have hTS_bij : Function.Bijective (T.rangeRestrict.comp S.subtype) := by
      refine ⟨fun s₁ s₂ hs => ?_, fun w => ?_⟩
      · have hs' : T (s₁.1 - s₂.1) = 0 := by
          have : T s₁.1 = T s₂.1 := congrArg Subtype.val hs
          rw [map_sub, this, sub_self]
        have hmem : s₁.1 - s₂.1 ∈ K := hs'
        have h0 : s₁.1 - s₂.1 = 0 :=
          Submodule.disjoint_def.1 hKS.disjoint _ hmem (S.sub_mem s₁.2 s₂.2)
        exact Subtype.ext (sub_eq_zero.1 h0)
      · rcases w with ⟨_, v, rfl⟩
        have hv : v ∈ K ⊔ S := by rw [hKS.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.1 hv with ⟨k, hk, s, hs, hks⟩
        refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
        change T s = T v
        rw [← hks, map_add, LinearMap.mem_ker.1 hk, zero_add]
    let eSW : ↥S ≃ₗ[F] ↥W := LinearEquiv.ofBijective _ hTS_bij
    let Φ : ↥W →ₗ[F] V := S.subtype.comp eSW.symm.toLinearMap
    have hTΦ : ∀ w : ↥W, T (Φ w) = w.1 := fun w => by
      have h := eSW.apply_symm_apply w
      exact congrArg Subtype.val h
    obtain ⟨R, hWKR⟩ := Submodule.exists_isCompl WK
    let eV : (↥WK × ↥R) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl WK R hWKR
    let PR : ↥R →ₗ[F] V :=
      { toFun := fun r => Φ (q • PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩)
        map_add' := fun r₁ r₂ => by
          have harg : (⟨T (r₁.1 + r₂.1), LinearMap.mem_range_self T _⟩ : ↥W) =
              ⟨T r₁.1, LinearMap.mem_range_self T r₁.1⟩ +
              ⟨T r₂.1, LinearMap.mem_range_self T r₂.1⟩ := by
            apply Subtype.ext; exact map_add T r₁.1 r₂.1
          change Φ (q • PW ⟨T (r₁ + r₂).1, LinearMap.mem_range_self T _⟩) =
            Φ (q • PW ⟨T r₁.1, LinearMap.mem_range_self T r₁.1⟩) +
            Φ (q • PW ⟨T r₂.1, LinearMap.mem_range_self T r₂.1⟩)
          rw [Submodule.coe_add, harg, map_add, smul_add, map_add]
        map_smul' := fun c r => by
          have harg : (⟨T (c • r.1), LinearMap.mem_range_self T _⟩ : ↥W) =
              c • ⟨T r.1, LinearMap.mem_range_self T r.1⟩ := by
            apply Subtype.ext; exact map_smul T c r.1
          change Φ (q • PW ⟨T (c • r).1, LinearMap.mem_range_self T _⟩) =
            c • Φ (q • PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩)
          rw [Submodule.coe_smul_of_tower, harg, map_smul, map_smul, map_smul, map_smul,
            smul_comm q c] }
    let P_lin : V →ₗ[F] V := ((WK.subtype.comp PWK).coprod PR).comp eV.symm.toLinearMap
    have hP_W : ∀ w : ↥W, P_lin w.1 = (PW w).1 := fun w => by
      have harg : w.1 = eV (⟨w.1, Submodule.mem_sup_left w.2⟩, 0) := by
        change w.1 = w.1 + 0; exact (add_zero w.1).symm
      change ((WK.subtype.comp PWK).coprod PR) (eV.symm w.1) = (PW w).1
      rw [harg, eV.symm_apply_apply, LinearMap.coprod_apply, map_zero, add_zero]
      exact hPWK_W w
    have hP_U : ∀ u : ↥U, P_lin u.1 = u.1 := fun u => by
      have harg : u.1 = eV (⟨u.1, hWK_eq ▸ Submodule.mem_sup_right u.2⟩, 0) := by
        change u.1 = u.1 + 0; exact (add_zero u.1).symm
      change ((WK.subtype.comp PWK).coprod PR) (eV.symm u.1) = u.1
      nth_rw 1 [harg]
      rw [eV.symm_apply_apply, LinearMap.coprod_apply, map_zero, add_zero]
      exact hPWK_U u
    have hP_R : ∀ r : ↥R, P_lin r.1 = Φ (q • PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩) :=
      fun r => by
        have harg : r.1 = eV (0, r) := by change r.1 = 0 + r.1; exact (zero_add r.1).symm
        change ((WK.subtype.comp PWK).coprod PR) (eV.symm r.1) = _
        nth_rw 1 [harg]
        rw [eV.symm_apply_apply, LinearMap.coprod_apply, map_zero, zero_add]
        rfl
    have hcomm : ∀ v : V, T (P_lin v) = q • P_lin (T v) := by
      intro v
      have hv_split : ∃ (w : ↥W) (u : ↥U) (r : ↥R), v = w.1 + u.1 + r.1 := by
        obtain ⟨wk, r, hvr⟩ : ∃ (wk : ↥WK) (r : ↥R), v = wk.1 + r.1 :=
          ⟨(eV.symm v).1, (eV.symm v).2, (eV.apply_symm_apply v).symm⟩
        have hwk : wk.1 ∈ W ⊔ U := by rw [← hWK_eq]; exact wk.2
        rcases Submodule.mem_sup.1 hwk with ⟨w, hw, u, hu, hwu⟩
        exact ⟨⟨w, hw⟩, ⟨u, hu⟩, r, by rw [hvr, hwu]⟩
      rcases hv_split with ⟨w, u, r, rfl⟩
      have huK : T u.1 = 0 := hU_le_K u.2
      simp only [map_add, hP_W, hP_U, hP_R, huK, smul_add, add_zero]
      have h1 : T (PW w).1 = q • (PW ⟨T w.1, LinearMap.mem_range_self T w.1⟩).1 :=
        congrArg Subtype.val (hPW w)
      have h2 : T (Φ (q • PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩)) =
          q • (PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩).1 :=
        hTΦ _
      have hTw : P_lin (T w.1) = (PW ⟨T w.1, LinearMap.mem_range_self T w.1⟩).1 :=
        hP_W ⟨T w.1, LinearMap.mem_range_self T w.1⟩
      have hTr : P_lin (T r.1) = (PW ⟨T r.1, LinearMap.mem_range_self T r.1⟩).1 :=
        hP_W ⟨T r.1, LinearMap.mem_range_self T r.1⟩
      rw [h1, h2, hTw, hTr]
    have hP_inj : Function.Injective P_lin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hTv_zero : q • P_lin (T v) = 0 := by
        rw [← hcomm v, hv, map_zero]
      have hPTv : P_lin (T v) = 0 := (smul_eq_zero.1 hTv_zero).resolve_left hq
      have hPW_Tv : PW ⟨T v, LinearMap.mem_range_self T v⟩ = 0 := by
        apply Subtype.ext
        rw [← hP_W ⟨T v, LinearMap.mem_range_self T v⟩]
        exact hPTv
      have hTv0 : T v = 0 := by
        have : (⟨T v, LinearMap.mem_range_self T v⟩ : ↥W) = 0 := PW.injective (by simpa using hPW_Tv)
        exact congrArg Subtype.val this
      have hvK : v ∈ WK := Submodule.mem_sup_right hTv0
      have hv_split : (eV.symm v).2 = 0 := by
        have h1 : eV (⟨v, hvK⟩, 0) = v := by change v + 0 = v; exact add_zero v
        have h2 : (eV.symm v) = (⟨v, hvK⟩, 0) := eV.injective (by rw [eV.apply_symm_apply, h1])
        exact congrArg Prod.snd h2
      have hvWU : (⟨v, hvK⟩ : ↥WK).1 ∈ W ⊔ U := by rw [← hWK_eq]; exact hvK
      obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.1 hvWU
      have hv_eq : v = w + u := hwu.symm
      have hPw : P_lin v = (PW ⟨w, hw⟩).1 + u := by
        rw [hv_eq, map_add, hP_W ⟨w, hw⟩, hP_U ⟨u, hu⟩]
      rw [hv] at hPw
      have hu_mem_W : u ∈ W := by
        have : u = -(PW ⟨w, hw⟩).1 := eq_neg_of_add_eq_zero_right hPw.symm
        rw [this]
        exact W.neg_mem (PW ⟨w, hw⟩).2
      have hu0 : u = 0 := Submodule.disjoint_def.1 hWU_disj u hu_mem_W hu
      have hPWw0 : PW ⟨w, hw⟩ = 0 := by
        apply Subtype.ext
        have : (PW ⟨w, hw⟩).1 + u = 0 := hPw.symm
        rw [hu0, add_zero] at this
        exact this
      have hw0 : w = 0 :=
        congrArg Subtype.val (PW.injective (hPWw0.trans (map_zero PW).symm))
      rw [hv_eq, hw0, hu0, add_zero]
    exact ⟨LinearEquiv.ofBijective P_lin (Finite.injective_iff_bijective.1 hP_inj), hcomm⟩

private theorem main_proof : type_of% @OMA.S_mo_405126.main := by
  intro F _ _ n A hAnil q q' hq hq'
  suffices hcard : ∀ (r : F), r ≠ 0 →
      Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = r • (B * A)} =
        Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = B * A} by
    exact (hcard q hq).trans (hcard q' hq').symm
  intro r hr
  rcases hAnil with ⟨k, hk⟩
  let E := Matrix.toLinAlgEquiv' (R := F) (n := Fin n)
  let T : Module.End F (Fin n → F) := E A
  have hTk : T ^ k = 0 := by
    dsimp only [T]
    rw [← map_pow, hk, map_zero]
  obtain ⟨P_lin, hP_lin⟩ := exists_conj_equiv k T hTk r hr
  have hTP : T * P_lin.toLinearMap = r • (P_lin.toLinearMap * T) :=
    LinearMap.ext hP_lin
  let P : Matrix (Fin n) (Fin n) F := E.symm P_lin.toLinearMap
  let Pinv : Matrix (Fin n) (Fin n) F := E.symm P_lin.symm.toLinearMap
  have hPPinv : P * Pinv = 1 := by
    dsimp only [P, Pinv]
    rw [← map_mul]
    have hcomp : P_lin.toLinearMap * P_lin.symm.toLinearMap = 1 := by
      ext v; simp
    rw [hcomp, map_one]
  have hPinvP : Pinv * P = 1 := by
    dsimp only [P, Pinv]
    rw [← map_mul]
    have hcomp : P_lin.symm.toLinearMap * P_lin.toLinearMap = 1 := by
      ext v; simp
    rw [hcomp, map_one]
  have hAP : A * P = r • (P * A) := by
    apply E.injective
    dsimp only [P]
    rw [map_mul, map_smul, map_mul, AlgEquiv.apply_symm_apply]
    exact hTP
  let e : {B : Matrix (Fin n) (Fin n) F // A * B = B * A} ≃
      {B : Matrix (Fin n) (Fin n) F // A * B = r • (B * A)} :=
    { toFun := fun B =>
        ⟨B.1 * P, by
          calc
            A * (B.1 * P) = (A * B.1) * P := by rw [Matrix.mul_assoc]
            _ = (B.1 * A) * P := by rw [B.2]
            _ = B.1 * (A * P) := by rw [Matrix.mul_assoc]
            _ = B.1 * (r • (P * A)) := by rw [hAP]
            _ = r • ((B.1 * P) * A) := by rw [Matrix.mul_smul, Matrix.mul_assoc]⟩
      invFun := fun C =>
        ⟨C.1 * Pinv, by
          have hPinvA : Pinv * A = r • (A * Pinv) := by
            calc
              Pinv * A = Pinv * (A * (P * Pinv)) := by rw [hPPinv, Matrix.mul_one]
              _ = Pinv * ((A * P) * Pinv) := by rw [Matrix.mul_assoc]
              _ = Pinv * ((r • (P * A)) * Pinv) := by rw [hAP]
              _ = r • ((Pinv * P) * (A * Pinv)) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
              _ = r • (A * Pinv) := by rw [hPinvP, Matrix.one_mul]
          calc
            A * (C.1 * Pinv) = (A * C.1) * Pinv := by rw [Matrix.mul_assoc]
            _ = (r • (C.1 * A)) * Pinv := by rw [C.2]
            _ = C.1 * (r • (A * Pinv)) := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            _ = C.1 * (Pinv * A) := by rw [← hPinvA]
            _ = (C.1 * Pinv) * A := by rw [Matrix.mul_assoc]⟩
      left_inv := fun B =>
        Subtype.ext (by change (B.1 * P) * Pinv = B.1; rw [Matrix.mul_assoc, hPPinv, Matrix.mul_one])
      right_inv := fun C =>
        Subtype.ext (by change (C.1 * Pinv) * P = C.1; rw [Matrix.mul_assoc, hPinvP, Matrix.mul_one]) }
  exact (Nat.card_congr e).symm

end OMA.MO405126Proof

theorem OMA.solution : type_of% @OMA.S_mo_405126.main :=
  OMA.MO405126Proof.main_proof
