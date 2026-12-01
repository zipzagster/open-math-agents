import OMAStatements.S_mo_443334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443334.main) := by
  intro h
  obtain ⟨⟨c, hc⟩⟩ := h (-5) (fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]) ⟨2, 0⟩ ⟨1, 1⟩
  have nd {x y : Zsqrtd (-5)} : x ∣ y → x.norm ∣ y.norm := fun ⟨k, hk⟩ => ⟨k.norm, hk ▸ Zsqrtd.norm_mul x k⟩
  have key (z : Zsqrtd (-5)) (h1 : ⟨2, 0⟩ ∣ z) (h2 : ⟨1, 1⟩ ∣ z) : c.norm ∣ z.norm :=
    nd <| Ideal.mem_span_singleton.1 <| show z ∈ Submodule.span (Zsqrtd (-5)) {c} by
      rw [← hc]; exact ⟨Ideal.mem_span_singleton.2 h1, Ideal.mem_span_singleton.2 h2⟩
  have hc' : c ∈ Ideal.span ({⟨2, 0⟩} : Set (Zsqrtd (-5))) ⊓ Ideal.span {⟨1, 1⟩} := hc ▸ Submodule.mem_span_singleton_self c
  obtain ⟨s, hs⟩ : (4 : ℤ) ∣ c.norm := nd (Ideal.mem_span_singleton.1 hc'.1)
  obtain ⟨t, ht⟩ : (6 : ℤ) ∣ c.norm := nd (Ideal.mem_span_singleton.1 hc'.2)
  have d12 : c.norm ∣ 12 := dvd_sub (key ⟨6, 0⟩ ⟨⟨3, 0⟩, by decide⟩ ⟨⟨1, -1⟩, by decide⟩)
    (key ⟨2, 2⟩ ⟨⟨1, 1⟩, by decide⟩ ⟨⟨2, 0⟩, by decide⟩)
  have hN : c.norm = c.re * c.re + 5 * (c.im * c.im) := by simp [Zsqrtd.norm]; ring
  have hpos : 0 ≤ c.norm := by rw [hN]; nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]
  have hle : c.norm ≤ 12 := Int.le_of_dvd (by decide) d12
  rcases (show c.norm = 0 ∨ c.norm = 12 by omega) with h0 | h12
  · exact absurd (h0 ▸ d12) (by decide)
  · rw [h12] at hN
    have b1 : -1 ≤ c.im := by nlinarith [mul_self_nonneg c.re, mul_self_nonneg (c.im + 2)]
    have b2 : c.im ≤ 1 := by nlinarith [mul_self_nonneg c.re, mul_self_nonneg (c.im - 2)]
    have b3 : -3 ≤ c.re := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg (c.re + 4)]
    have b4 : c.re ≤ 3 := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg (c.re - 4)]
    interval_cases c.im <;> interval_cases c.re <;> omega
