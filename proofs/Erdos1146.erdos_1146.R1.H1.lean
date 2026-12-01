import OMAReductions.R_Erdos1146_erdos_1146_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1.H1 := by
  classical
  intro h B
  dsimp only
  intro pos ltone
  change 0 < schnirelmannDensity B at pos
  change schnirelmannDensity B < 1 at ltone
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt pos
  have dens : ∀ n : ℕ, 1 ≤ n → 1*n ≤ (q+1)*((Finset.Ioc 0 n).filter fun x => x∈B).card := by
    intro n hn
    let K := ((Finset.Ioc 0 n).filter fun x => x∈B).card
    have hd := hq.le.trans (schnirelmannDensity_le_div (A:=B) (n:=n) (by omega))
    have hr : (1:ℝ)*n ≤ (K:ℝ)*(q+1) := (div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < n by omega))).mp hd
    change 1*n ≤ (q+1)*K
    push_cast at hr
    exact_mod_cast (by simpa [mul_comm] using hr : (1:ℝ)*n ≤ ((q:ℝ)+1)*K)
  have miss : ∃ m : ℕ, 1 ≤ m ∧ m∉B := by
    by_contra! hm
    apply ltone.ne
    apply schnirelmannDensity_eq_one_iff.mpr
    intro n hn
    apply hm n
    simp at hn
    omega
  obtain ⟨r,s,hs,⟨N,hN,hsmall⟩,hbig⟩ := h B ⟨1,q+1,by decide,by omega,dens⟩ miss
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have strict : schnirelmannDensity B < (r:ℝ)/s := by
    apply (schnirelmannDensity_le_div (A:=B) (n:=N) (by omega)).trans_lt
    apply (div_lt_div_iff₀ hn' hs').mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hsmall :
      ((Finset.Ioc 0 N).filter fun x => x∈B).card * s < r * N)
  apply strict.trans_le
  apply le_schnirelmannDensity_iff.mpr
  intro n hn
  apply (div_le_div_iff₀ hs' (by exact_mod_cast hn)).mpr
  let S : Set ℕ := ({k | ∃ a b : ℕ, k=2^a*3^b} ∪ {0}) + (B ∪ {0})
  have inc : ((Finset.Ioc 0 n).filter fun x =>
      x∈B ∨ ∃ a b : ℕ, 2^a*3^b≤x ∧ (x=2^a*3^b ∨ x-2^a*3^b∈B)) ⊆
      (Finset.Ioc 0 n).filter fun x => x∈S := by
    intro x hx
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rcases hx with bx|⟨a,b,hle,hx|bx⟩
    · exact ⟨0,Or.inr rfl,x,Or.inl bx,zero_add _⟩
    · exact ⟨2^a*3^b,Or.inl ⟨a,b,rfl⟩,0,Or.inr rfl,(add_zero _).trans hx.symm⟩
    · exact ⟨2^a*3^b,Or.inl ⟨a,b,rfl⟩,x-2^a*3^b,Or.inl bx,Nat.add_sub_of_le hle⟩
  have last := (hbig n hn).trans (Nat.mul_le_mul_left s (Finset.card_le_card inc))
  change (r:ℝ)*n ≤ (((Finset.Ioc 0 n).filter fun x => x∈S).card:ℝ)*s
  exact_mod_cast (by simpa only [Nat.mul_comm s] using last :
    r*n ≤ ((Finset.Ioc 0 n).filter fun x => x∈S).card*s)
