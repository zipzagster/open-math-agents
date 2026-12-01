import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1
import Mathlib

namespace OMA.E1209iiidH1

lemma four_dvd_pow (k : ℕ) (hk : 1 ≤ k) : 4 ∣ 2 ^ (2 ^ k) := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
  rw [hj, pow_add]
  exact Dvd.intro _ rfl

lemma sqfree_of (n k : ℕ) (hn4 : n % 4 ≠ 0) (hk : 1 ≤ k)
    (hp : ∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))) :
    Squarefree (n + 2 ^ (2 ^ k)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p pp hdvd
  have hpos : 0 < n + 2 ^ (2 ^ k) := by positivity
  have hsq : p ^ 2 ∣ n + 2 ^ (2 ^ k) := by rw [sq]; exact hdvd
  by_cases h2 : p = 2
  · subst h2
    have h4 : 4 ∣ n + 2 ^ (2 ^ k) := by simpa using hsq
    have := (Nat.dvd_add_left (four_dvd_pow k hk)).mp h4
    omega
  · have h3 : 3 ≤ p := by
      have := pp.two_le
      omega
    exact hp p pp h3 (Nat.le_of_dvd hpos hsq) hsq

end OMA.E1209iiidH1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1.H1 := by
  rintro ⟨n, hn4, h⟩
  refine ⟨n, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K, hK⟩
  obtain ⟨k, hk, hp⟩ := h (K + 1)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkK : K + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hmem : k ∈ {k : ℕ | Squarefree (n + 2 ^ (2 ^ k))} :=
    OMA.E1209iiidH1.sqfree_of n k hn4 hk1 hp
  have := hK hmem
  omega
