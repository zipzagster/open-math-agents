import OMAStatements.S_mo_418572

namespace MO418572Proof

open Polynomial

private lemma span_powers_quot_le {k : Type*} [Field k] {p : Polynomial k} (hp : p ≠ 0)
    (J : Ideal (Polynomial k)) (hpJ : p ∈ J) :
    Submodule.span k (Set.range fun i : Fin p.natDegree =>
      Ideal.Quotient.mk J (X ^ (i : ℕ))) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  let q : Polynomial k := p * C (p.leadingCoeff⁻¹)
  have hq_monic : q.Monic := monic_mul_leadingCoeff_inv hp
  have hq_deg : q.natDegree = p.natDegree := natDegree_mul_leadingCoeff_inv _ hp
  have hdiff : Ideal.Quotient.mk J g = Ideal.Quotient.mk J (g %ₘ q) := by
    rw [Ideal.Quotient.eq]
    have hsub := modByMonic_eq_sub_mul_div g q
    have heq : g - g %ₘ q = (g /ₘ q) * C (p.leadingCoeff⁻¹) * p := by
      rw [hsub]; dsimp [q]; ring
    rw [heq]
    exact J.mul_mem_left _ hpJ
  rw [hdiff]
  have hlt : g %ₘ q = 0 ∨ (g %ₘ q).natDegree < p.natDegree := by
    by_cases hz : g %ₘ q = 0
    · exact Or.inl hz
    · right
      rw [← hq_deg]
      exact natDegree_lt_natDegree hz (degree_modByMonic_lt g hq_monic)
  have hsum : g %ₘ q = ∑ i : Fin p.natDegree, (g %ₘ q).coeff i • X ^ (i : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (g %ₘ q).coeff i • X ^ i)]
    rcases hlt with hz | hdeg
    · simp [hz]
    · simp only [smul_eq_C_mul]
      exact (g %ₘ q).as_sum_range_C_mul_X_pow' hdeg
  have hmk : Ideal.Quotient.mk J (g %ₘ q) =
      ∑ i : Fin p.natDegree, (g %ₘ q).coeff i • Ideal.Quotient.mk J (X ^ (i : ℕ)) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Submodule.Quotient.mk_smul J ((g %ₘ q).coeff i) (X ^ (i : ℕ))
  rw [hmk]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma finite_and_finrank_le_of_span_powers {k : Type*} [Field k] {p : Polynomial k}
    (hp : p ≠ 0) (J : Ideal (Polynomial k)) (hpJ : p ∈ J) :
    Module.Finite k (Polynomial k ⧸ J) ∧
      Module.finrank k (Polynomial k ⧸ J) ≤ p.natDegree := by
  classical
  let v : Fin p.natDegree → Polynomial k ⧸ J := fun i => Ideal.Quotient.mk J (X ^ (i : ℕ))
  let s : Finset (Polynomial k ⧸ J) := Finset.univ.image v
  have hspan : Submodule.span k (s : Set (Polynomial k ⧸ J)) = ⊤ := by
    simpa [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, v] using
      span_powers_quot_le hp J hpJ
  have hfin : Module.Finite k (Polynomial k ⧸ J) := by
    rw [Module.finite_def, ← hspan]
    exact Submodule.fg_span s.finite_toSet
  have hle : Module.finrank k (Polynomial k ⧸ J) ≤ p.natDegree := by
    have h1 := finrank_span_le_card (R := k) (M := Polynomial k ⧸ J) (s : Set _)
    rw [hspan, finrank_top] at h1
    simpa [s] using h1.trans (by simpa [s] using (Finset.card_image_le (f := v) (s := Finset.univ)))
  exact ⟨hfin, hle⟩

private lemma exists_minimal_primitive {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (I : Ideal (Polynomial R)) (hI : I ≠ ⊥)
    (hfree : Module.Free R (Polynomial R ⧸ I)) :
    ∃ f₀ : Polynomial R, f₀ ∈ I ∧ f₀ ≠ 0 ∧
      (∀ g ∈ I, g ≠ 0 → f₀.natDegree ≤ g.natDegree) ∧
      (1 : R) ∈ Ideal.span (Set.range fun i : Fin (f₀.natDegree + 1) => f₀.coeff i) := by
  have hS : Set.Nonempty {n : ℕ | ∃ g ∈ I, g ≠ 0 ∧ g.natDegree = n} := by
    obtain ⟨g, hgI, hg0⟩ : ∃ g ∈ I, g ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Ideal.ext fun x => ⟨fun hx => by simpa using h x hx, fun hx => hx ▸ I.zero_mem⟩)
    exact ⟨g.natDegree, g, hgI, hg0, rfl⟩
  classical
  let d := Nat.find hS
  obtain ⟨f, hfI, hf0, hfdeg⟩ := Nat.find_spec hS
  have hmin : ∀ g ∈ I, g ≠ 0 → d ≤ g.natDegree := fun g hgI hg0 =>
    Nat.find_min' hS ⟨g, hgI, hg0, rfl⟩
  let Cf : Ideal R := Ideal.span (Set.range fun i : Fin (d + 1) => f.coeff i)
  let c : R := Submodule.IsPrincipal.generator Cf
  have hCf : Cf = Ideal.span {c} :=
    (Submodule.IsPrincipal.span_singleton_generator Cf).symm
  have hfd_mem : f.coeff d ∈ Cf := Submodule.subset_span ⟨⟨d, Nat.lt_succ_self d⟩, rfl⟩
  rw [hCf, Ideal.mem_span_singleton] at hfd_mem
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_dvd_iff] at hfd_mem
    have hlead : f.leadingCoeff = 0 := by rwa [leadingCoeff, hfdeg]
    exact hf0 (leadingCoeff_eq_zero.mp hlead)
  have hdiv : ∀ i : Fin (d + 1), ∃ u : R, f.coeff i = c * u := by
    intro i
    have hi : f.coeff i ∈ Cf := Submodule.subset_span ⟨i, rfl⟩
    rw [hCf, Ideal.mem_span_singleton] at hi
    exact hi
  choose u hu using hdiv
  let f₀ : Polynomial R := ∑ i : Fin (d + 1), C (u i) * X ^ (i : ℕ)
  have hf_eq : f = C c * f₀ := by
    ext n
    rw [coeff_C_mul]
    by_cases hn : n < d + 1
    · rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp [hu ⟨n, hn⟩]
      · intro j _ hjne
        rw [if_neg]
        intro hjn
        exact hjne (Fin.ext hjn.symm)
      · intro hmem
        exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin (d + 1))) hmem
    · have hfn : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hf0n : f₀.coeff n = 0 := by
        dsimp [f₀]
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      rw [hfn, hf0n, mul_zero]
  have hf₀_I : f₀ ∈ I := by
    have hsmul : c • Ideal.Quotient.mk I f₀ = 0 := by
      change Ideal.Quotient.mk I (c • f₀) = 0
      rw [smul_eq_C_mul, ← hf_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hfI
    have := hfree
    rcases smul_eq_zero.mp hsmul with hc_zero | hmk
    · exact absurd hc_zero hc0
    · exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hf₀_0 : f₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf_eq
    exact hf0 hf_eq
  have hf₀_deg : f₀.natDegree = d := by
    have h1 := congrArg natDegree hf_eq
    rw [natDegree_C_mul hc0, hfdeg] at h1
    exact h1.symm
  have h1_mem : (1 : R) ∈ Ideal.span (Set.range fun i : Fin (f₀.natDegree + 1) => f₀.coeff i) := by
    have hc_mem : c ∈ Cf := by
      rw [hCf, Ideal.mem_span_singleton]
    rw [Submodule.mem_span_range_iff_exists_fun] at hc_mem
    rcases hc_mem with ⟨r, hr⟩
    have hmul : c * ∑ i : Fin (d + 1), r i * f₀.coeff i = c * 1 := by
      rw [Finset.mul_sum, mul_one]
      calc ∑ i : Fin (d + 1), c * (r i * f₀.coeff i)
          = ∑ i : Fin (d + 1), r i * (c * f₀.coeff i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin (d + 1), r i * f.coeff i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hf_eq, coeff_C_mul]
        _ = c := by simpa [smul_eq_mul] using hr
    have hsum1 : ∑ i : Fin (d + 1), r i * f₀.coeff i = 1 := mul_left_cancel₀ hc0 hmul
    rw [hf₀_deg, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨r, by simpa [smul_eq_mul] using hsum1⟩
  exact ⟨f₀, hf₀_I, hf₀_0, fun g hgI hg0 => by rw [hf₀_deg]; exact hmin g hgI hg0, h1_mem⟩

private lemma pow_leadingCoeff_mul_mem_span {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal (Polynomial R)) (f₀ : Polynomial R) (hf₀I : f₀ ∈ I) (_hf₀0 : f₀ ≠ 0)
    (hmin : ∀ g ∈ I, g ≠ 0 → f₀.natDegree ≤ g.natDegree) :
    ∀ g ∈ I, ∃ k : ℕ, (f₀.leadingCoeff ^ k) • g ∈ Ideal.span {f₀} := by
  intro g hgI
  have hstrong : ∀ n : ℕ, ∀ g ∈ I, g.natDegree ≤ n →
      ∃ k : ℕ, (f₀.leadingCoeff ^ k) • g ∈ Ideal.span {f₀} := by
    intro n
    induction n with
    | zero =>
      intro g hgI hdeg
      by_cases hg0 : g = 0
      · subst hg0; exact ⟨0, by simp⟩
      · have hle := hmin g hgI hg0
        have hd0 : f₀.natDegree = 0 := by omega
        let q := C g.leadingCoeff
        have hdiff : f₀.leadingCoeff • g - q * f₀ = 0 := by
          ext m
          rw [coeff_sub, coeff_zero]
          by_cases hm : m = 0
          · subst hm
            dsimp [q]
            rw [coeff_smul, smul_eq_mul, coeff_C_mul, leadingCoeff, leadingCoeff,
              Nat.eq_zero_of_le_zero hdeg, hd0, mul_comm, sub_self]
          · have h1 : (f₀.leadingCoeff • g).coeff m = 0 := by
              rw [coeff_smul, smul_eq_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
            have h2 : (q * f₀).coeff m = 0 := by
              rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
            rw [h1, h2, sub_zero]
        refine ⟨1, ?_⟩
        rw [pow_one, ← sub_add_cancel (f₀.leadingCoeff • g) (q * f₀), hdiff, zero_add]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_left f₀ q)
    | succ n ih =>
      intro g hgI hdeg
      by_cases hg0 : g = 0
      · subst hg0; exact ⟨0, by simp⟩
      · by_cases hlt : g.natDegree ≤ n
        · exact ih g hgI hlt
        · have hge : f₀.natDegree ≤ g.natDegree := hmin g hgI hg0
          have hgdeg : g.natDegree = n + 1 := by omega
          let t := C g.leadingCoeff * X ^ (g.natDegree - f₀.natDegree)
          let g' := f₀.leadingCoeff • g - t * f₀
          have hg'I : g' ∈ I := by
            have hsm : f₀.leadingCoeff • g ∈ I := by
              rw [smul_eq_C_mul]; exact I.mul_mem_left _ hgI
            exact I.sub_mem hsm (I.mul_mem_left _ hf₀I)
          have hg'deg : g'.natDegree ≤ n := by
            by_cases hg'0 : g' = 0
            · simp [hg'0]
            · suffices ∀ m ≥ g.natDegree, g'.coeff m = 0 by
                have hlt' : g'.natDegree < g.natDegree := by
                  by_contra hnot
                  exact leadingCoeff_ne_zero.mpr hg'0 (this g'.natDegree (by omega))
                omega
              intro m hm
              dsimp [g', t]
              rw [coeff_sub, coeff_smul, smul_eq_mul, mul_assoc, coeff_C_mul]
              by_cases hmeq : m = g.natDegree
              · subst hmeq
                have hsub : g.natDegree - (g.natDegree - f₀.natDegree) = f₀.natDegree := by omega
                rw [coeff_X_pow_mul', if_pos (by omega), hsub, leadingCoeff, leadingCoeff,
                  mul_comm, sub_self]
              · have h1 : g.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
                have h2 : (X ^ (g.natDegree - f₀.natDegree) * f₀).coeff m = 0 := by
                  rw [coeff_X_pow_mul']
                  split_ifs with hle2
                  · exact coeff_eq_zero_of_natDegree_lt (by omega)
                  · rfl
                rw [h1, h2, mul_zero, mul_zero, sub_zero]
          obtain ⟨k, hk⟩ := ih g' hg'I hg'deg
          refine ⟨k + 1, ?_⟩
          have hpow : f₀.leadingCoeff ^ (k + 1) • g =
              f₀.leadingCoeff ^ k • g' + (C (f₀.leadingCoeff ^ k) * t) * f₀ := by
            dsimp [g']
            rw [smul_sub, smul_smul, ← pow_succ]
            simp only [smul_eq_C_mul]
            ring
          rw [hpow]
          exact Ideal.add_mem _ hk (Ideal.mem_span_singleton.mpr (dvd_mul_left f₀ _))
  exact hstrong g.natDegree g hgI le_rfl

private lemma clear_denom_finset {R : Type*} [CommRing R] [IsDomain R]
    {α : Type*} (s : Finset α) (c : α → FractionRing R) :
    ∃ D : R, D ≠ 0 ∧ ∀ i ∈ s, ∃ r : R,
      algebraMap R (FractionRing R) D * c i = algebraMap R (FractionRing R) r := by
  classical
  have h1 : ∀ i : α, ∃ num : R, ∃ den : R, den ≠ 0 ∧
      c i = algebraMap R (FractionRing R) num / algebraMap R (FractionRing R) den := by
    intro i
    obtain ⟨num, den, hden_mem, hq⟩ := IsFractionRing.div_surjective (A := R) (c i)
    exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden_mem, hq.symm⟩
  choose num den hden0 hceq using h1
  let D : R := ∏ i ∈ s, den i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden0 i
  refine ⟨D, hD0, fun i hi => ⟨num i * ∏ j ∈ s.erase i, den j, ?_⟩⟩
  have hsplit : D = den i * ∏ j ∈ s.erase i, den j := (Finset.mul_prod_erase s den hi).symm
  have hdenK : algebraMap R (FractionRing R) (den i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr (hden0 i)
  rw [hsplit, hceq i, map_mul, map_mul]
  field_simp [hdenK]

private theorem main_proof : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (I : Ideal (Polynomial R)), I ≠ ⊥ → Module.Free R (Polynomial R ⧸ I) →
    ∃ f : Polynomial R, f.Monic ∧ I = Ideal.span {f} := by
  intro R _ _ _ I hI hfree
  classical
  obtain ⟨f₀, hf₀I, hf₀0, hmin, h1_mem⟩ := exists_minimal_primitive I hI hfree
  let d := f₀.natDegree
  let M := Polynomial R ⧸ I
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Module.Basis ι R M := Module.Free.chooseBasis R M
  let K := FractionRing R
  let f₀K : Polynomial K := f₀.map (algebraMap R K)
  have hf₀K_0 : f₀K ≠ 0 := by
    intro h0
    exact hf₀0 (Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
      (by simpa [f₀K] using h0))
  have hf₀K_deg : f₀K.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) f₀
  let φK : Polynomial R →+* Polynomial K ⧸ Ideal.span {f₀K} :=
    (Ideal.Quotient.mk (Ideal.span {f₀K})).comp (Polynomial.mapRingHom (algebraMap R K))
  have hφK_ker : ∀ g ∈ I, φK g = 0 := by
    intro g hgI
    obtain ⟨k, hk⟩ := pow_leadingCoeff_mul_mem_span I f₀ hf₀I hf₀0 hmin g hgI
    rw [Ideal.mem_span_singleton] at hk
    rcases hk with ⟨q, hq⟩
    have hmap := congrArg (Polynomial.map (algebraMap R K)) hq
    rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, _root_.map_pow,
      Polynomial.map_mul] at hmap
    have haK : algebraMap R K f₀.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
        (leadingCoeff_ne_zero.mpr hf₀0)
    have hak : (algebraMap R K f₀.leadingCoeff) ^ k ≠ 0 := pow_ne_zero k haK
    have hdvd : f₀K ∣ g.map (algebraMap R K) := by
      refine ⟨C ((algebraMap R K f₀.leadingCoeff) ^ k)⁻¹ * q.map (algebraMap R K), ?_⟩
      have h1 : C ((algebraMap R K f₀.leadingCoeff) ^ k) * g.map (algebraMap R K) =
          C ((algebraMap R K f₀.leadingCoeff) ^ k) * (f₀K *
            (C ((algebraMap R K f₀.leadingCoeff) ^ k)⁻¹ * q.map (algebraMap R K))) := by
        rw [hmap]
        have hinv : C ((algebraMap R K f₀.leadingCoeff) ^ k) *
            C ((algebraMap R K f₀.leadingCoeff) ^ k)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hak, map_one]
        calc f₀.map (algebraMap R K) * q.map (algebraMap R K)
            = f₀K * q.map (algebraMap R K) := rfl
          _ = f₀K * ((C ((algebraMap R K f₀.leadingCoeff) ^ k) *
              C ((algebraMap R K f₀.leadingCoeff) ^ k)⁻¹) * q.map (algebraMap R K)) := by
            rw [hinv, one_mul]
          _ = C ((algebraMap R K f₀.leadingCoeff) ^ k) * (f₀K *
              (C ((algebraMap R K f₀.leadingCoeff) ^ k)⁻¹ * q.map (algebraMap R K))) := by ring
      exact mul_left_cancel₀ (C_ne_zero.mpr hak) h1
    change Ideal.Quotient.mk (Ideal.span {f₀K}) (g.map (algebraMap R K)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd
  let ψ : M →ₗ[R] (Polynomial K ⧸ Ideal.span {f₀K}) :=
    { toFun := Ideal.Quotient.lift I φK hφK_ker
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.lift I φK hφK_ker (Ideal.Quotient.mk I (r • g)) =
          r • Ideal.Quotient.lift I φK hφK_ker (Ideal.Quotient.mk I g)
        rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, smul_eq_C_mul]
        change Ideal.Quotient.mk (Ideal.span {f₀K}) ((C r * g).map (algebraMap R K)) =
          r • Ideal.Quotient.mk (Ideal.span {f₀K}) (g.map (algebraMap R K))
        rw [Polynomial.map_mul, Polynomial.map_C, ← smul_eq_C_mul]
        have hsm : Ideal.Quotient.mk (Ideal.span {f₀K})
            (algebraMap R K r • g.map (algebraMap R K)) =
            algebraMap R K r • Ideal.Quotient.mk (Ideal.span {f₀K}) (g.map (algebraMap R K)) :=
          Submodule.Quotient.mk_smul _ _ _
        rw [hsm, IsScalarTower.algebraMap_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {f₀K}) (g.map (algebraMap R K)) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨qK, hqK⟩
    obtain ⟨D, hD0, hD⟩ := clear_denom_finset (Finset.range (qK.natDegree + 1)) qK.coeff
    let rK : ℕ → R := fun i => if hi : i ∈ Finset.range (qK.natDegree + 1) then
      Classical.choose (hD i hi) else 0
    have hrK : ∀ i ∈ Finset.range (qK.natDegree + 1),
        algebraMap R K D * qK.coeff i = algebraMap R K (rK i) := by
      intro i hi
      simp only [rK, dif_pos hi]
      exact Classical.choose_spec (hD i hi)
    let qR : Polynomial R := ∑ i ∈ Finset.range (qK.natDegree + 1), C (rK i) * X ^ i
    have hqR_map : qR.map (algebraMap R K) = C (algebraMap R K D) * qK := by
      ext n
      rw [coeff_map, coeff_C_mul]
      by_cases hn : n ∈ Finset.range (qK.natDegree + 1)
      · dsimp [qR]
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single n]
        · simp [hrK n hn]
        · intro j _ hjne
          rw [if_neg hjne.symm]
        · intro hmem
          exact absurd hn hmem
      · have hq0 : qK.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [Finset.mem_range, not_lt] at hn; exact hn)
        have hqR0 : qR.coeff n = 0 := by
          dsimp [qR]
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [coeff_C_mul_X_pow, if_neg]
          intro hjn
          exact hn (hjn ▸ hj)
        rw [hqR0, hq0, map_zero, mul_zero]
    have hmul_map : (D • g).map (algebraMap R K) = (f₀ * qR).map (algebraMap R K) := by
      rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, hqK, Polynomial.map_mul, hqR_map]
      change C (algebraMap R K D) * (f₀K * qK) = f₀K * (C (algebraMap R K D) * qK)
      ring
    have hmul_R : D • g = f₀ * qR :=
      Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) hmul_map
    have hmem : D • g ∈ I := hmul_R ▸ I.mul_mem_right qR hf₀I
    have hsmul : D • Ideal.Quotient.mk I g = 0 := by
      change Ideal.Quotient.mk I (D • g) = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem]
    have := hfree
    rcases smul_eq_zero.mp hsmul with hD_zero | hmk
    · exact absurd hD_zero hD0
    · exact hmk
  obtain ⟨hK_fin, hK_rank⟩ :=
    finite_and_finrank_le_of_span_powers hf₀K_0 (Ideal.span {f₀K}) (Ideal.mem_span_singleton_self _)
  let w : ι → Polynomial K ⧸ Ideal.span {f₀K} := fun i => ψ (b i)
  have hw_lin : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    obtain ⟨D, hD0, hD⟩ := clear_denom_finset s c
    let r : ι → R := fun j => if hj : j ∈ s then Classical.choose (hD j hj) else 0
    have hr : ∀ j ∈ s, algebraMap R K D * c j = algebraMap R K (r j) := by
      intro j hj
      simp only [r, dif_pos hj]
      exact Classical.choose_spec (hD j hj)
    have hD_smul : (algebraMap R K D) • (∑ j ∈ s, c j • w j) = 0 := by
      rw [hsum, smul_zero]
    rw [Finset.smul_sum] at hD_smul
    have hsum_R : ψ (∑ j ∈ s, r j • b j) = 0 := by
      rw [map_sum]
      calc ∑ j ∈ s, ψ (r j • b j)
          = ∑ j ∈ s, (algebraMap R K (r j)) • w j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ψ.map_smul]
            simp only [IsScalarTower.algebraMap_smul, w]
        _ = ∑ j ∈ s, (algebraMap R K D * c j) • w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hr j hj]
        _ = ∑ j ∈ s, (algebraMap R K D) • (c j • w j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul]
        _ = 0 := hD_smul
    have hzero_R : ∑ j ∈ s, r j • b j = 0 := hψ_inj (by simpa using hsum_R)
    have hr_i : r i = 0 := (linearIndependent_iff'.mp b.linearIndependent) s r hzero_R i hi
    have hmul0 : algebraMap R K D * c i = 0 := by
      rw [hr i hi, hr_i, map_zero]
    have hDK0 : algebraMap R K D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hD0
    exact (mul_eq_zero.mp hmul0).resolve_left hDK0
  have hι_fin : Finite ι := hw_lin.finite
  let : Fintype ι := Fintype.ofFinite ι
  have hι_le_d : Fintype.card ι ≤ d :=
    hw_lin.fintype_card_le_finrank.trans (hK_rank.trans_eq hf₀K_deg)
  have hu_lin : LinearIndependent R (fun i : Fin d => Ideal.Quotient.mk I (X ^ (i : ℕ))) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    let g : Polynomial R := ∑ j : Fin d, C (r j) * X ^ (j : ℕ)
    have hgI : g ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      calc Ideal.Quotient.mk I g
          = ∑ j : Fin d, Ideal.Quotient.mk I (C (r j) * X ^ (j : ℕ)) := map_sum _ _ _
        _ = ∑ j : Fin d, r j • Ideal.Quotient.mk I (X ^ (j : ℕ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← smul_eq_C_mul]
            rfl
        _ = 0 := hr
    have hg0 : g = 0 := by
      by_contra hgne
      have hle := hmin g hgI hgne
      have hdeg_lt : g.natDegree < d := by
        have hd_pos : 0 < d := i.pos
        have hle_pred : g.natDegree ≤ d - 1 := by
          dsimp [g]
          refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          exact (natDegree_C_mul_X_pow_le (r j) j).trans (Nat.le_pred_of_lt j.isLt)
        omega
      omega
    have hci := congrArg (fun p : Polynomial R => p.coeff i) hg0
    dsimp [g] at hci
    rw [finsetSum_coeff] at hci
    simp only [coeff_C_mul_X_pow] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hjne
      rw [if_neg (fun h => hjne (Fin.ext h.symm))]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have : Module.Finite R M := Module.Finite.of_basis b
  have hd_le_ι : d ≤ Fintype.card ι := by
    have h1 := hu_lin.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_eq_card_basis b] at h1
  have hcard_eq : Fintype.card ι = d := le_antisymm hι_le_d hd_le_ι
  have hunit : IsUnit f₀.leadingCoeff := by
    by_contra hnu
    have hsp : Ideal.span {f₀.leadingCoeff} ≠ ⊤ := by
      rwa [ne_eq, Ideal.span_singleton_eq_top]
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hsp
    have ha_m : f₀.leadingCoeff ∈ m := hm_le (Ideal.mem_span_singleton_self _)
    let k := R ⧸ m
    let : Field k := Ideal.Quotient.field m
    let πm : R →+* k := Ideal.Quotient.mk m
    let φm : Polynomial R →+* Polynomial k := Polynomial.mapRingHom πm
    let Im : Ideal (Polynomial k) := Ideal.map φm I
    let Q := Polynomial k ⧸ Im
    let f₀m : Polynomial k := φm f₀
    have hf₀m_I : f₀m ∈ Im := Ideal.mem_map_of_mem φm hf₀I
    have hf₀m_0 : f₀m ≠ 0 := by
      intro h0
      rw [Submodule.mem_span_range_iff_exists_fun] at h1_mem
      rcases h1_mem with ⟨r, hr⟩
      have h1k := congrArg πm hr
      simp only [smul_eq_mul, map_sum, map_mul, map_one] at h1k
      have hzero : (∑ i : Fin (f₀.natDegree + 1), πm (r i) * πm (f₀.coeff i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hci : πm (f₀.coeff i) = f₀m.coeff i := (coeff_map πm i).symm
        rw [hci, h0, coeff_zero, mul_zero]
      rw [hzero] at h1k
      exact one_ne_zero h1k.symm
    have hf₀m_deg : f₀m.natDegree < d := by
      have hle : f₀m.natDegree ≤ d := natDegree_map_le
      have hne : f₀m.natDegree ≠ d := by
        intro heq
        have hlead : f₀m.leadingCoeff = 0 := by
          rw [leadingCoeff, heq]
          change (f₀.map πm).coeff f₀.natDegree = 0
          rw [coeff_map, ← leadingCoeff, Ideal.Quotient.eq_zero_iff_mem]
          exact ha_m
        exact hf₀m_0 (leadingCoeff_eq_zero.mp hlead)
      omega
    obtain ⟨hQ_fin, hQ_rank⟩ := finite_and_finrank_le_of_span_powers hf₀m_0 Im hf₀m_I
    let Φ : M →+* Q :=
      Ideal.Quotient.lift I ((Ideal.Quotient.mk Im).comp φm) fun g hgI =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φm hgI)
    have hΦ_smul : ∀ (r : R) (x : M), Φ (r • x) = πm r • Φ x := by
      intro r x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Φ (Ideal.Quotient.mk I (r • g)) = πm r • Φ (Ideal.Quotient.mk I g)
      rw [smul_eq_C_mul]
      change Ideal.Quotient.mk Im (φm (C r * g)) = πm r • Ideal.Quotient.mk Im (φm g)
      have hsm : φm (C r * g) = πm r • φm g := by
        have hC : φm (C r) = C (πm r) := Polynomial.map_C πm
        rw [map_mul, hC, smul_eq_C_mul]
      rw [hsm]
      exact Submodule.Quotient.mk_smul Im (πm r) (φm g)
    have hφm_surj : Function.Surjective φm :=
      Polynomial.map_surjective πm Ideal.Quotient.mk_surjective
    have hΦ_ker : ∀ x : M, Φ x = 0 → x ∈ (m • ⊤ : Submodule R M) := by
      intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Im (φm g) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective φm hφm_surj] at hx
      rcases hx with ⟨h, hhI, hhg⟩
      have hdiff : Ideal.Quotient.mk I g = Ideal.Quotient.mk I (g - h) := by
        rw [Ideal.Quotient.eq]
        simpa using hhI
      rw [hdiff]
      have hsum_gh : g - h = ∑ j ∈ Finset.range ((g - h).natDegree + 1),
          (g - h).coeff j • X ^ j := by
        simp only [smul_eq_C_mul]
        exact (g - h).as_sum_range_C_mul_X_pow
      rw [hsum_gh, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hcoeff_m : (g - h).coeff j ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change πm ((g - h).coeff j) = 0
        rw [← coeff_map πm j, show (g - h).map πm = φm (g - h) from rfl, map_sub, hhg, sub_self,
          coeff_zero]
      have hsm : Ideal.Quotient.mk I ((g - h).coeff j • X ^ j) =
          (g - h).coeff j • Ideal.Quotient.mk I (X ^ j) := rfl
      rw [hsm]
      exact Submodule.smul_mem_smul hcoeff_m trivial
    have hrepr_m : ∀ x ∈ (m • ⊤ : Submodule R M), ∀ i : ι, b.repr x i ∈ m := by
      let T : Submodule R M :=
        { carrier := {x | ∀ i : ι, b.repr x i ∈ m}
          zero_mem' := fun i => by simp
          add_mem' := fun hx hy i => by
            rw [map_add, Finsupp.add_apply]; exact m.add_mem (hx i) (hy i)
          smul_mem' := fun r x hx i => by
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact m.mul_mem_left r (hx i) }
      have hle : (m • ⊤ : Submodule R M) ≤ T :=
        Submodule.smul_le.mpr fun r hr x _ i => by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact m.mul_mem_right _ hr
      exact fun x hx => hle hx
    have hq_lin : LinearIndependent k (fun i : ι => Φ (b i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      choose r hr using fun j => Ideal.Quotient.mk_surjective (c j)
      have hΦ_0 : Φ (∑ j : ι, r j • b j) = 0 := by
        rw [map_sum]
        calc ∑ j : ι, Φ (r j • b j)
            = ∑ j : ι, c j • Φ (b j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hΦ_smul, hr j]
          _ = 0 := hc
      have hmem_m := hΦ_ker _ hΦ_0
      have hri := hrepr_m _ hmem_m i
      rw [map_sum] at hri
      have hcoeff_i : (∑ j : ι, b.repr (r j • b j)) i = r i := by
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [hcoeff_i] at hri
      rw [← hr i]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hri
    have hd_le_Q := hq_lin.fintype_card_le_finrank
    rw [hcard_eq] at hd_le_Q
    change d ≤ Module.finrank k (Polynomial k ⧸ Im) at hd_le_Q
    omega
  obtain ⟨u, hu⟩ := hunit
  let f : Polynomial R := C (↑u⁻¹ : R) * f₀
  have hlc_ne : (↑u⁻¹ : R) * f₀.leadingCoeff ≠ 0 := by
    rw [← hu, Units.inv_mul]
    exact one_ne_zero
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff_mul' (by simpa [leadingCoeff_C] using hlc_ne),
      leadingCoeff_C, ← hu, Units.inv_mul]
  have hfI : f ∈ I := I.mul_mem_left _ hf₀I
  have hf_deg : f.natDegree = d := by
    rw [natDegree_mul' (by simpa [leadingCoeff_C] using hlc_ne), natDegree_C, zero_add]
  refine ⟨f, hf_monic, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfI))⟩
  intro g hgI
  rw [Ideal.mem_span_singleton]
  have hmod_I : g %ₘ f ∈ I := by
    rw [modByMonic_eq_sub_mul_div g f]
    exact I.sub_mem hgI (I.mul_mem_right _ hfI)
  have hmod_0 : g %ₘ f = 0 := by
    by_contra hne
    have hle := hmin (g %ₘ f) hmod_I hne
    have hlt : (g %ₘ f).natDegree < d := by
      rw [← hf_deg]
      exact natDegree_lt_natDegree hne (degree_modByMonic_lt g hf_monic)
    omega
  exact ⟨g /ₘ f, by rw [← add_zero (f * (g /ₘ f)), ← hmod_0, add_comm, modByMonic_add_div g f]⟩

end MO418572Proof

theorem OMA.solution : type_of% @OMA.S_mo_418572.main :=
  MO418572Proof.main_proof
