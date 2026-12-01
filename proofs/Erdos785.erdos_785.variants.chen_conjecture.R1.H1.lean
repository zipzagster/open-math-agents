import OMAReductions.R_Erdos785_erdos_785_variants_chen_conjecture_R1

open Filter
open scoped Pointwise

private theorem eventual_rational_bound (P : ℕ → ℕ)
    (hl : limsup (fun x : ℕ => ((P x : ℝ) / (x : ℝ) : EReal)) atTop <
      ((3 / 2 : ℝ) : EReal)) :
    ∃ q X : ℕ, 0 < q ∧ ∀ x ≥ X, 2 * q * P x ≤ (3 * q - 1) * x := by
  obtain ⟨r, hlr, hr⟩ := exists_between hl
  have hrTop : r ≠ ⊤ := ne_of_lt (hr.trans_le le_top)
  have hrBot : r ≠ ⊥ := ne_of_gt (bot_le.trans_lt hlr)
  rw [← EReal.coe_toReal hrTop hrBot] at hlr hr
  have hr' : r.toReal < 3 / 2 := EReal.coe_lt_coe_iff.mp hr
  have hgap : 0 < 3 - 2 * r.toReal := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt ((1 : ℝ) / (3 - 2 * r.toReal))
  have hq' : 0 < (q : ℝ) := (div_pos zero_lt_one hgap).trans hq
  have hqNat : 0 < q := by exact_mod_cast hq'
  have hcoef : 2 * (q : ℝ) * r.toReal ≤ 3 * q - 1 := by
    have h := (div_lt_iff₀ hgap).mp hq
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlr)
  refine ⟨q, max X 1, hqNat, ?_⟩
  intro x hx
  have hxPos : 0 < (x : ℝ) := by
    exact_mod_cast (show 0 < x from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right X 1).trans hx))
  have hxRatio : (P x : ℝ) / x < r.toReal :=
    EReal.coe_lt_coe_iff.mp (hX x ((le_max_left X 1).trans hx))
  have hxProd := (div_lt_iff₀ hxPos).mp hxRatio
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [show 1 ≤ 3 * q by omega]
  calc
    2 * (q : ℝ) * P x ≤ 2 * q * (r.toReal * x) :=
      mul_le_mul_of_nonneg_left hxProd.le (by positivity)
    _ = (2 * q * r.toReal) * x := by ring
    _ ≤ (3 * q - 1) * x := mul_le_mul_of_nonneg_right hcoef hxPos.le

theorem OMA.solution : OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1.H1 := by
  intro h A B hA hB hA0 hB0 hsum hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsum
  have cover : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = n :=
    ⟨N₀, fun n hn => Set.mem_add.mp (hN₀ n hn)⟩
  let P : ℕ → ℕ := fun x => Erdos785.counting A x * Erdos785.counting B x
  have hb := eventual_rational_bound P (by simpa [P] using hlim)
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨M, hM⟩ := exists_nat_gt y
  obtain ⟨N, hN⟩ := h A B hA hB hA0 hB0 cover hb M
  refine eventually_atTop.mpr ⟨N, fun x hx => ?_⟩
  have hx' : (x : ℝ) + M ≤ Erdos785.counting A x * Erdos785.counting B x := by
    exact_mod_cast hN x hx
  linarith
