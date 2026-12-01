import OMAReductions.R_Erdos488_erdos_488_R1

/-!
# Step H1 of the reduction Erdos488.erdos_488.R1

Replace `A` by its divisibility-minimal subset `A'`: every element of `A` has a divisor in `A'`
(strong induction), so both sets have the same multiples, `A'` is primitive, its elements are at
least 2 and at most `max A`. Apply H2 to `A'` and clear the denominators of the rational inequality.
-/

namespace Erdos488Prim

lemma exists_prim_dvd (A : Finset ℕ) (h0 : 0 ∉ A) :
    ∀ a ∈ A, ∃ b ∈ A.filter (fun a => ∀ b ∈ A, b ∣ a → b = a), b ∣ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases hp : ∀ b ∈ A, b ∣ a → b = a
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩, dvd_rfl⟩
    · push Not at hp
      obtain ⟨b, hb, hba, hne⟩ := hp
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
      have hlt : b < a := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hba) hne
      obtain ⟨c, hc, hcb⟩ := ih b hlt hb
      exact ⟨c, hc, hcb.trans hba⟩

end Erdos488Prim

open Erdos488Prim in
theorem OMA.solution : OMA.R_Erdos488_erdos_488_R1.H1 := by
  intro h2 A hA h0 h1 n m hmn hmax
  set A' := A.filter (fun a => ∀ b ∈ A, b ∣ a → b = a) with hA'
  have hsub : A' ⊆ A := Finset.filter_subset _ _
  have hne' : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb, -⟩ := exists_prim_dvd A h0 a ha
    exact ⟨b, hb⟩
  have htwo : ∀ a ∈ A', 2 ≤ a := by
    intro a ha
    have ha' := hsub ha
    have h0' : a ≠ 0 := fun h => h0 (h ▸ ha')
    have h1' : a ≠ 1 := fun h => h1 (h ▸ ha')
    omega
  have hanti : ∀ a ∈ A', ∀ b ∈ A', a ∣ b → a = b := by
    intro a ha b hb hab
    exact (Finset.mem_filter.mp hb).2 a (hsub ha) hab
  have hle : ∀ a ∈ A', a ≤ n := by
    intro a ha
    have h := Finset.le_max (hsub ha)
    exact WithBot.coe_le_coe.mp (h.trans hmax)
  have key := h2 A' hne' htwo hanti n m hmn hle
  have hfilt : ∀ t : ℕ, (Finset.Icc 1 t).filter (· ∈ {n : ℕ | n ≥ 1 ∧ ∃ a ∈ A, a ∣ n}) =
      (Finset.Icc 1 t).filter (fun k => ∃ a ∈ A', a ∣ k) := by
    intro t
    apply Finset.filter_congr
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    show (k ≥ 1 ∧ ∃ a ∈ A, a ∣ k) ↔ _
    constructor
    · rintro ⟨-, a, ha, hak⟩
      obtain ⟨b, hb, hba⟩ := exists_prim_dvd A h0 a ha
      exact ⟨b, hb, hba.trans hak⟩
    · rintro ⟨a, ha, hak⟩
      exact ⟨hk1, a, hsub ha, hak⟩
  rw [hfilt m, hfilt n]
  have hn0 : 0 < n := by
    obtain ⟨a, ha⟩ := hne'
    have := htwo a ha
    have := hle a ha
    omega
  have hn : (0 : ℚ) < n := by exact_mod_cast hn0
  have hm : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_div_iff₀ hm hn]
  have key' := (Nat.cast_lt (α := ℚ)).mpr key
  push_cast at key'
  linarith
