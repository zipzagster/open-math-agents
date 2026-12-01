import OMAStatements.S_oeis_a289654
import Mathlib

namespace Mesh443

def cell {n : ℕ} (a b z : Fin n) : ℕ := if z < a then 0 else if z < b then 1 else 2

def occurs {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j, i < j ∧ p i < p j ∧ ∀ z, z ≠ i → z ≠ j →
    Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false

lemma no_middle {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    {z : Fin n} (hz : i < z ∧ z < j) : False := by
  have hzi : z ≠ i := by omega
  have hzj : z ≠ j := by omega
  have hh := h z hzi hzj
  have hc : cell i j z = 1 := by simp [cell, show ¬ z < i by omega, hz.2]
  rw [hc] at hh
  by_cases ha : p z < p i
  · simp only [cell, if_pos ha] at hh
    exact (by decide : Nat.testBit 443 (3 * 1 + 0) ≠ false) hh
  · by_cases hb : p z < p j
    · simp only [cell, if_neg ha, if_pos hb] at hh
      exact (by decide : Nat.testBit 443 (3 * 1 + 1) ≠ false) hh
    · simp only [cell, if_neg ha, if_neg hb] at hh
      exact (by decide : Nat.testBit 443 (3 * 1 + 2) ≠ false) hh

lemma adjacent {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    j.val = i.val + 1 := by
  by_contra hn
  have hlt : i.val + 1 < j.val := by omega
  let z : Fin n := ⟨i.val + 1, by omega⟩
  apply no_middle p i j h (z := z)
  constructor <;> simp only [Fin.lt_def, z] <;> omega

lemma no_middle_value {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    {z : Fin n} (hz : p i < p z ∧ p z < p j) : False := by
  have hzi : z ≠ i := by intro he; subst z; exact (lt_irrefl _) hz.1
  have hzj : z ≠ j := by intro he; subst z; exact (lt_irrefl _) hz.2
  have hh := h z hzi hzj
  have hc : cell (p i) (p j) (p z) = 1 := by
    simp [cell, show ¬ p z < p i by omega, hz.2]
  rw [hc] at hh
  by_cases ha : z < i
  · simp only [cell, if_pos ha] at hh
    exact (by decide : Nat.testBit 443 (3 * 0 + 1) ≠ false) hh
  · by_cases hb : z < j
    · simp only [cell, if_neg ha, if_pos hb] at hh
      exact (by decide : Nat.testBit 443 (3 * 1 + 1) ≠ false) hh
    · simp only [cell, if_neg ha, if_neg hb] at hh
      exact (by decide : Nat.testBit 443 (3 * 2 + 1) ≠ false) hh

lemma adjacent_values {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : p i < p j) (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    (p j).val = (p i).val + 1 := by
  by_contra hn
  have hlt : (p i).val + 1 < (p j).val := by omega
  let y : Fin n := ⟨(p i).val + 1, by omega⟩
  let z := p.symm y
  apply no_middle_value p i j h (z := z)
  have hpz : p z = y := by simp [z]
  rw [hpz]
  constructor <;> simp only [Fin.lt_def, y] <;> omega

lemma left_above {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hzi : z < i)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    p j < p z := by
  have hzi' : z ≠ i := by omega
  have hzj' : z ≠ j := by omega
  have hh := h z hzi' hzj'
  have hc : cell i j z = 0 := by simp [cell, hzi]
  rw [hc] at hh
  have hpi : p z ≠ p i := by
    intro he
    exact hzi' (p.injective he)
  have hpj : p z ≠ p j := by
    intro he
    exact hzj' (p.injective he)
  by_contra ht
  have hlt : p z < p j := by omega
  by_cases ha : p z < p i
  · simp only [cell, if_pos ha] at hh
    exact (by decide : Nat.testBit 443 (3 * 0 + 0) ≠ false) hh
  · simp only [cell, if_neg ha, if_pos hlt] at hh
    exact (by decide : Nat.testBit 443 (3 * 0 + 1) ≠ false) hh

lemma right_below {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hjz : j < z)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    p z < p i := by
  have hzi : z ≠ i := by omega
  have hzj : z ≠ j := by omega
  have hh := h z hzi hzj
  have hc : cell i j z = 2 := by simp [cell, show ¬ z < i by omega, show ¬ z < j by omega]
  rw [hc] at hh
  by_contra ht
  by_cases hb : p z < p j
  · simp only [cell, if_neg ht, if_pos hb] at hh
    exact (by decide : Nat.testBit 443 (3 * 2 + 1) ≠ false) hh
  · simp only [cell, if_neg ht, if_neg hb] at hh
    exact (by decide : Nat.testBit 443 (3 * 2 + 2) ≠ false) hh

def avoids321 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k, i < j ∧ j < k ∧ p k < p j ∧ p j < p i

lemma no_both_sides {n : ℕ} (p : Equiv.Perm (Fin n)) (i j l r : Fin n)
    (hij : i < j) (hpij : p i < p j) (hli : l < i) (hjr : j < r)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : False := by
  have hl := left_above p i j l hij hpij hli h
  have hr := right_below p i j r hij hpij hjr h
  apply ha
  exact ⟨l, i, r, hli, lt_trans hij hjr, hr, lt_trans hpij hl⟩

lemma at_an_end {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (hpij : p i < p j)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : i.val = 0 ∨ j.val + 1 = n := by
  by_cases hi : i.val = 0
  · exact Or.inl hi
  · by_cases hj : j.val + 1 = n
    · exact Or.inr hj
    · have hn : 0 < n := by omega
      let l : Fin n := ⟨0, hn⟩
      let r : Fin n := ⟨n-1, by omega⟩
      exfalso
      apply no_both_sides p i j l r hij hpij
      · simp only [Fin.lt_def, l]; omega
      · simp only [Fin.lt_def, r]; omega
      · exact h
      · exact ha

lemma increasing_left {n : ℕ} (p : Equiv.Perm (Fin n)) (i j x y : Fin n)
    (hij : i < j) (hpij : p i < p j) (hxy : x < y) (hyi : y < i)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : p x < p y := by
  have hneq : p x ≠ p y := fun he => (ne_of_lt hxy) (p.injective he)
  by_contra hn
  have hdesc : p y < p x := by omega
  have hy := left_above p i j y hij hpij hyi h
  apply ha
  exact ⟨x, y, i, hxy, hyi, lt_trans hpij hy, hdesc⟩

lemma increasing_right {n : ℕ} (p : Equiv.Perm (Fin n)) (i j x y : Fin n)
    (hij : i < j) (hpij : p i < p j) (hjx : j < x) (hxy : x < y)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : p x < p y := by
  have hneq : p x ≠ p y := fun he => (ne_of_lt hxy) (p.injective he)
  by_contra hn
  have hdesc : p y < p x := by omega
  have hx := right_below p i j x hij hpij hjx h
  apply ha
  exact ⟨i, x, y, lt_trans hij hjx, hxy, hdesc, hx⟩

lemma front_has_largest {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (hpij : p i < p j) (hi : i.val = 0)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    (p j).val + 1 = n := by
  have hn : 0 < n := by omega
  by_contra ht
  have hj := adjacent p i j hij h
  let y : Fin n := ⟨n - 1, by omega⟩
  let z := p.symm y
  have hpz : p z = y := by simp [z]
  have hzi : z ≠ i := by
    intro he
    have hh := congrArg Fin.val hpz
    rw [he] at hh
    simp only [y] at hh
    have hpj := (p j).isLt
    omega
  have hzj : z ≠ j := by
    intro he
    have hh := congrArg Fin.val hpz
    rw [he] at hh
    simp only [y] at hh
    have hpj := (p j).isLt
    omega
  have hjz : j < z := by
    have hziVal : z.val ≠ i.val := fun he => hzi (Fin.ext he)
    have hzjVal : z.val ≠ j.val := fun he => hzj (Fin.ext he)
    simp only [Fin.lt_def]
    omega
  have hb := right_below p i j z hij hpij hjz h
  have hh := congrArg Fin.val hpz
  simp only [y] at hh
  have hpj := (p j).isLt
  omega

lemma back_has_smallest {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (hpij : p i < p j) (hj : j.val + 1 = n)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false) :
    (p i).val = 0 := by
  have hn : 0 < n := by omega
  by_contra ht
  have hadj := adjacent p i j hij h
  let y : Fin n := ⟨0, hn⟩
  let z := p.symm y
  have hpz : p z = y := by simp [z]
  have hzi : z ≠ i := by
    intro he
    have hh := congrArg Fin.val hpz
    rw [he] at hh
    simp only [y] at hh
    omega
  have hzj : z ≠ j := by
    intro he
    have hh := congrArg Fin.val hpz
    rw [he] at hh
    simp only [y] at hh
    omega
  have hzl : z < i := by
    have hziVal : z.val ≠ i.val := fun he => hzi (Fin.ext he)
    have hzjVal : z.val ≠ j.val := fun he => hzj (Fin.ext he)
    have hzBound := z.isLt
    simp only [Fin.lt_def]
    omega
  have hb := left_above p i j z hij hpij hzl h
  have hh := congrArg Fin.val hpz
  simp only [y] at hh
  omega

lemma front_rest {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hi : i.val = 0) (hjz : j < z)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : (p z).val + 2 = z.val := by
  have hidx := adjacent p i j hij h
  have hval := adjacent_values p i j hpij h
  have htop := front_has_largest p i j hij hpij hi h
  have hpi : (p i).val = n - 2 := by omega
  have hn : 2 ≤ n := by have := j.isLt; omega
  let shift (x : Fin (n - 2)) : Fin n := ⟨x.val + 2, by have := x.isLt; omega⟩
  have hshift (x : Fin (n - 2)) : j < shift x := by
    simp only [Fin.lt_def, shift]; omega
  let f (x : Fin (n - 2)) : Fin (n - 2) :=
    ⟨(p (shift x)).val, by
      have hb := right_below p i j (shift x) hij hpij (hshift x) h
      simp only [Fin.lt_def] at hb
      omega⟩
  have hf : StrictMono f := by
    intro x y hxy
    have hxy' : shift x < shift y := by
      simp only [Fin.lt_def, shift]
      exact Nat.add_lt_add_right hxy 2
    have hh := increasing_right p i j (shift x) (shift y) hij hpij (hshift x) hxy' h ha
    exact hh
  have hz : 2 ≤ z.val := by simp only [Fin.lt_def] at hjz; omega
  let x : Fin (n - 2) := ⟨z.val - 2, by have := z.isLt; omega⟩
  have hx : shift x = z := by apply Fin.ext; simp only [shift, x]; omega
  have he := congrArg Fin.val (hf.apply_eq (x := x))
  simp only [f] at he
  rw [hx] at he
  simp only [x] at he
  omega

lemma back_rest {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hj : j.val + 1 = n) (hzi : z < i)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) : (p z).val = z.val + 2 := by
  have hidx := adjacent p i j hij h
  have hval := adjacent_values p i j hpij h
  have hbot := back_has_smallest p i j hij hpij hj h
  have hpi : (p j).val = 1 := by omega
  have hn : 2 ≤ n := by have := j.isLt; omega
  let shift (x : Fin (n - 2)) : Fin n := ⟨x.val, by have := x.isLt; omega⟩
  have hshift (x : Fin (n - 2)) : shift x < i := by
    have := x.isLt
    simp only [Fin.lt_def, shift]; omega
  have hsmall (x : Fin (n - 2)) : 2 ≤ (p (shift x)).val := by
    have hb := left_above p i j (shift x) hij hpij (hshift x) h
    simp only [Fin.lt_def] at hb
    omega
  let f (x : Fin (n - 2)) : Fin (n - 2) :=
    ⟨(p (shift x)).val - 2, by have := (p (shift x)).isLt; omega⟩
  have hf : StrictMono f := by
    intro x y hxy
    have hxy' : shift x < shift y := by simpa only [Fin.lt_def, shift] using hxy
    have hh := increasing_left p i j (shift x) (shift y) hij hpij hxy' (hshift y) h ha
    have hx := hsmall x
    have hy := hsmall y
    simp only [Fin.lt_def] at hh ⊢
    dsimp [f]
    omega
  let x : Fin (n - 2) := ⟨z.val, by have := z.isLt; simp only [Fin.lt_def] at hzi; omega⟩
  have hx : shift x = z := by apply Fin.ext; rfl
  have he := congrArg Fin.val (hf.apply_eq (x := x))
  have hlow := hsmall x
  rw [hx] at hlow
  simp only [f] at he
  rw [hx] at he
  simp only [x] at he
  omega

lemma front_formula {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hi : i.val = 0)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) :
    (p z).val = if z.val < 2 then z.val + (n - 2) else z.val - 2 := by
  have hn : 2 ≤ n := by have := j.isLt; omega
  have idx := adjacent p i j hij h
  have hp := adjacent_values p i j hpij h
  have ht := front_has_largest p i j hij hpij hi h
  by_cases hzi : z = i
  · subst z
    split_ifs <;> omega
  · by_cases hzj : z = j
    · subst z
      split_ifs <;> omega
    · have hzival : z.val ≠ i.val := fun he => hzi (Fin.ext he)
      have hzjval : z.val ≠ j.val := fun he => hzj (Fin.ext he)
      have hz : j < z := by simp only [Fin.lt_def]; omega
      have hr := front_rest p i j z hij hpij hi hz h ha
      split_ifs <;> omega

lemma back_formula {n : ℕ} (p : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hij : i < j) (hpij : p i < p j) (hj : j.val + 1 = n)
    (h : ∀ z, z ≠ i → z ≠ j →
      Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false)
    (ha : avoids321 p) :
    (p z).val = if z.val + 2 < n then z.val + 2 else z.val - (n - 2) := by
  have hn : 2 ≤ n := by have := j.isLt; omega
  have idx := adjacent p i j hij h
  have hp := adjacent_values p i j hpij h
  have ht := back_has_smallest p i j hij hpij hj h
  by_cases hzi : z = i
  · subst z
    split_ifs <;> omega
  · by_cases hzj : z = j
    · subst z
      split_ifs <;> omega
    · have hzival : z.val ≠ i.val := fun he => hzi (Fin.ext he)
      have hzjval : z.val ≠ j.val := fun he => hzj (Fin.ext he)
      have zb := z.isLt
      have hz : z < i := by simp only [Fin.lt_def]; omega
      have hr := back_rest p i j z hij hpij hj hz h ha
      split_ifs <;> omega

def front {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ z, (p z).val = if z.val < 2 then z.val + (n - 2) else z.val - 2

def back {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ z, (p z).val = if z.val + 2 < n then z.val + 2 else z.val - (n - 2)

lemma classification {n : ℕ} (p : Equiv.Perm (Fin n))
    (ha : avoids321 p) (ho : occurs p) : front p ∨ back p := by
  obtain ⟨i, j, hij, hpij, h⟩ := ho
  rcases at_an_end p i j hij hpij h ha with hi | hj
  · left
    intro z
    exact front_formula p i j z hij hpij hi h ha
  · right
    intro z
    exact back_formula p i j z hij hpij hj h ha

lemma front_back_disjoint {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n))
    (hf : front p) (hb : back p) : False := by
  let z : Fin n := ⟨0, by omega⟩
  have h1 := hf z
  have h2 := hb z
  simp only [z] at h1 h2
  simp only [if_pos (by omega : (0 : ℕ) < 2), if_pos (by omega : (0 : ℕ) + 2 < n)] at h1 h2
  omega

lemma same_front {n : ℕ} (p q : Equiv.Perm (Fin n)) (hp : front p) (hq : front q) : p = q := by
  ext z
  rw [hp z, hq z]

lemma same_back {n : ℕ} (p q : Equiv.Perm (Fin n)) (hp : back p) (hq : back q) : p = q := by
  ext z
  rw [hp z, hq z]

lemma count_at_most_two (n : ℕ) (hn : 5 ≤ n) :
    Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} ≤ 2 := by
  classical
  let tag (p : {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p}) : Bool := decide (front p.val)
  have hinj : Function.Injective tag := by
    intro p q he
    rcases classification p.val p.property.1 p.property.2 with hp | hp <;>
    rcases classification q.val q.property.1 q.property.2 with hq | hq
    · apply Subtype.ext
      exact same_front _ _ hp hq
    · have ht : tag p = true := by simp [tag, hp]
      have hf : tag q = false := by
        have hqf : ¬ front q.val := fun hf => front_back_disjoint hn q.val hf hq
        simp [tag, hqf]
      rw [ht, hf] at he
      contradiction
    · have hf : tag p = false := by
        have hpf : ¬ front p.val := fun hf => front_back_disjoint hn p.val hf hp
        simp [tag, hpf]
      have ht : tag q = true := by simp [tag, hq]
      rw [hf, ht] at he
      contradiction
    · apply Subtype.ext
      exact same_back _ _ hp hq
  have hc := Fintype.card_le_of_injective tag hinj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using hc

lemma back_avoids {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n)) (hb : back p) : avoids321 p := by
  intro h
  obtain ⟨i,j,k,hij,hjk,hki,hji⟩ := h
  have hi := hb i
  have hj := hb j
  have hk := hb k
  split_ifs at hi hj hk <;> simp only [Fin.lt_def] at * <;> omega

lemma back_occurs {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n)) (hb : back p) : occurs p := by
  let i : Fin n := ⟨n-2, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  have hij : i < j := by simp only [Fin.lt_def, i, j]; omega
  have hpi : (p i).val = 0 := by
    have hv := hb i
    change (p i).val = (if (n-2)+2 < n then (n-2)+2 else (n-2)-(n-2)) at hv
    split_ifs at hv <;> omega
  have hpj : (p j).val = 1 := by
    have hv := hb j
    change (p j).val = (if (n-1)+2 < n then (n-1)+2 else (n-1)-(n-2)) at hv
    split_ifs at hv <;> omega
  have hpij : p i < p j := by simp only [Fin.lt_def]; omega
  refine ⟨i,j,hij,hpij,?_⟩
  intro z hzi hzj
  have hzival : z.val ≠ i.val := fun he => hzi (Fin.ext he)
  have hzjval : z.val ≠ j.val := fun he => hzj (Fin.ext he)
  have hzlt : z < i := by have := z.isLt; simp only [Fin.lt_def, i, j] at *; omega
  have hpz : p j < p z := by
    have hv := hb z
    simp only [Fin.lt_def] at hzlt ⊢
    simp only [i] at hzlt
    split_ifs at hv <;> omega
  have hcell : cell i j z = 0 := by simp [cell, hzlt]
  have hvcell : cell (p i) (p j) (p z) = 2 := by
    simp [cell, show ¬ p z < p i by omega, show ¬ p z < p j by omega]
  rw [hcell, hvcell]
  decide

lemma front_avoids {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n)) (hf : front p) : avoids321 p := by
  intro h
  obtain ⟨i,j,k,hij,hjk,hki,hji⟩ := h
  have hi := hf i
  have hj := hf j
  have hk := hf k
  split_ifs at hi hj hk <;> simp only [Fin.lt_def] at * <;> omega

lemma front_occurs {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n)) (hf : front p) : occurs p := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i < j := by simp only [Fin.lt_def, i, j]; omega
  have hpi : (p i).val = n-2 := by
    have hv := hf i
    change (p i).val = (if 0 < 2 then 0+(n-2) else 0-2) at hv
    split_ifs at hv <;> omega
  have hpj : (p j).val = n-1 := by
    have hv := hf j
    change (p j).val = (if 1 < 2 then 1+(n-2) else 1-2) at hv
    split_ifs at hv <;> omega
  have hpij : p i < p j := by simp only [Fin.lt_def]; omega
  refine ⟨i,j,hij,hpij,?_⟩
  intro z hzi hzj
  have hzival : z.val ≠ i.val := fun he => hzi (Fin.ext he)
  have hzjval : z.val ≠ j.val := fun he => hzj (Fin.ext he)
  have hzlt : j < z := by simp only [Fin.lt_def, i, j] at *; omega
  have hpz : p z < p i := by
    have hv := hf z
    simp only [Fin.lt_def] at hzlt ⊢
    simp only [j] at hzlt
    split_ifs at hv <;> omega
  have hcell : cell i j z = 2 := by
    simp [cell, show ¬ z < i by omega, show ¬ z < j by omega]
  have hvcell : cell (p i) (p j) (p z) = 0 := by simp [cell, hpz]
  rw [hcell, hvcell]
  decide

def shiftTwo (n : ℕ) : Equiv.Perm (Fin n) := (finRotate n).trans (finRotate n)

lemma shiftTwo_val {n : ℕ} (hn : 5 ≤ n) (z : Fin n) :
    (shiftTwo n z).val = if z.val + 2 < n then z.val + 2 else z.val - (n - 2) := by
  haveI : NeZero n := ⟨by omega⟩
  have hone : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [shiftTwo, Equiv.trans_apply, finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', hone]
  have hz := z.isLt
  split_ifs <;> omega

lemma shiftTwo_inv_val {n : ℕ} (hn : 5 ≤ n) (z : Fin n) :
    ((shiftTwo n).symm z).val = if z.val < 2 then z.val + (n - 2) else z.val - 2 := by
  let w := (shiftTwo n).symm z
  have hw := shiftTwo_val hn w
  have hrew : shiftTwo n w = z := by simp [w]
  rw [hrew] at hw
  have hwlt := w.isLt
  have hzlt := z.isLt
  split_ifs at hw ⊢ <;> omega

lemma count_exactly_two (n : ℕ) (hn : 5 ≤ n) :
    Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} = 2 := by
  classical
  let p := shiftTwo n
  let q := (shiftTwo n).symm
  have hp : back p := fun z => shiftTwo_val hn z
  have hq : front q := fun z => shiftTwo_inv_val hn z
  have hpq : p ≠ q := by
    intro he
    have hpf : front p := he ▸ hq
    exact front_back_disjoint hn p hpf hp
  let a : {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} :=
    ⟨p, back_avoids hn p hp, back_occurs hn p hp⟩
  let b : {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} :=
    ⟨q, front_avoids hn q hq, front_occurs hn q hq⟩
  have hab : a ≠ b := by
    intro he
    exact hpq (congrArg Subtype.val he)
  have hl : 1 < Fintype.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} :=
    Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
  have hu := count_at_most_two n hn
  rw [Nat.card_eq_fintype_card] at hu ⊢
  omega

lemma avoiding_count (n : ℕ) (hn : 5 ≤ n) :
    Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬ occurs p} =
      Nat.card {p : Equiv.Perm (Fin n) // avoids321 p} - 2 := by
  classical
  let A := {p : Equiv.Perm (Fin n) // avoids321 p}
  let e1 : {x : A // ¬ occurs x.val} ≃ {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬ occurs p} :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
     fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
     by rintro ⟨⟨p,hp⟩,hq⟩; rfl,
     by rintro ⟨p,hp,hq⟩; rfl⟩
  let e2 : {x : A // occurs x.val} ≃ {p : Equiv.Perm (Fin n) // avoids321 p ∧ occurs p} :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
     fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
     by rintro ⟨⟨p,hp⟩,hq⟩; rfl,
     by rintro ⟨p,hp,hq⟩; rfl⟩
  have hc := Fintype.card_subtype_compl (fun x : A => occurs x.val)
  have h1 := Fintype.card_congr e1
  have h2 := Fintype.card_congr e2
  have htwo := count_exactly_two n hn
  simp only [Nat.card_eq_fintype_card] at htwo ⊢
  change Fintype.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬ occurs p} = Fintype.card A - 2
  omega

def record {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, j < i → p j < p i

lemma avoids_iff_nonrecords {n : ℕ} (p : Equiv.Perm (Fin n)) :
    avoids321 p ↔ ∀ i j, i < j → ¬record p i → ¬record p j → p i < p j := by
  constructor
  · intro ha i j hij hni hnj
    by_contra hnot
    have hneq : p i ≠ p j := fun he => (ne_of_lt hij) (p.injective he)
    have hji : p j < p i := by omega
    have hk : ∃ k, k < i ∧ p i < p k := by
      unfold record at hni
      push_neg at hni
      obtain ⟨k,hki,hik⟩ := hni
      have hne : p i ≠ p k := fun he => (ne_of_gt hki) (p.injective he)
      exact ⟨k,hki,by omega⟩
    obtain ⟨k,hki,hik⟩ := hk
    exact ha ⟨k,i,j,hki,hij,hji,hik⟩
  · intro h ⟨i,j,k,hij,hjk,hkj,hji⟩
    have hnj : ¬record p j := by
      intro hr
      have hlt := hr i hij
      omega
    have hnk : ¬record p k := by
      intro hr
      have hlt := hr j hjk
      omega
    have hlt := h j k hjk hnj hnk
    omega

noncomputable def prefixMax {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  Finset.univ.sup (fun j : Fin n => if j ≤ i then (p j).val else 0)

lemma val_le_prefixMax {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (h : j ≤ i) :
    (p j).val ≤ prefixMax p i := by
  unfold prefixMax
  have hh := Finset.le_sup (f := fun x : Fin n => if x ≤ i then (p x).val else 0) (Finset.mem_univ j)
  simpa only [if_pos h] using hh

lemma prefixMax_lt {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : prefixMax p i < n := by
  have hn : 0 < n := by have := i.isLt; omega
  unfold prefixMax
  apply (Finset.sup_lt_iff hn).2
  intro j hj
  split_ifs
  · exact (p j).isLt
  · exact hn

lemma prefixMax_monotone {n : ℕ} (p : Equiv.Perm (Fin n)) : Monotone (prefixMax p) := by
  intro i j hij
  unfold prefixMax
  apply Finset.sup_le
  intro k hk
  by_cases hki : k ≤ i
  · simp only [if_pos hki]
    have hkj : k ≤ j := le_trans hki hij
    have hh := Finset.le_sup (f := fun x : Fin n => if x ≤ j then (p x).val else 0) (Finset.mem_univ k)
    simpa only [if_pos hkj] using hh
  · simp only [if_neg hki, zero_le]

lemma index_le_prefixMax {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : i.val ≤ prefixMax p i := by
  let f (j : Fin (i.val + 1)) : Fin (prefixMax p i + 1) :=
    ⟨(p ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩).val, by
      have hj : (⟨j.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin n) ≤ i := by
        simp only [Fin.le_def]; have := j.isLt; omega
      have hh := val_le_prefixMax p i _ hj
      omega⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Fin.ext
    have hval : (f x).val = (f y).val := congrArg (fun t : Fin (prefixMax p i + 1) => t.val) he
    have hp : p ⟨x.val, by have := x.isLt; have := i.isLt; omega⟩ =
        p ⟨y.val, by have := y.isLt; have := i.isLt; omega⟩ := Fin.ext hval
    have hh := p.injective hp
    exact congrArg (fun t : Fin n => t.val) hh
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

lemma prefixMax_eq_at_record {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (hr : record p i) : prefixMax p i = (p i).val := by
  apply le_antisymm
  · unfold prefixMax
    apply Finset.sup_le
    intro j hj
    by_cases hji : j ≤ i
    · simp only [if_pos hji]
      rcases hji.lt_or_eq with hlt | rfl
      · exact Nat.le_of_lt (hr j hlt)
      · exact le_rfl
    · simp only [if_neg hji, zero_le]
  · exact val_le_prefixMax p i i le_rfl

lemma record_iff_prefix_below {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    record p i ↔ ∀ j, j < i → prefixMax p j < (p i).val := by
  constructor
  · intro hr j hji
    have hpi : 0 < (p i).val := by have hh := hr j hji; omega
    unfold prefixMax
    apply (Finset.sup_lt_iff hpi).2
    intro k hk
    by_cases hkj : k ≤ j
    · simp only [if_pos hkj]
      exact hr k (lt_of_le_of_lt hkj hji)
    · simp only [if_neg hkj]
      exact hpi
  · intro hr j hji
    change (p j).val < (p i).val
    exact lt_of_le_of_lt (val_le_prefixMax p j j le_rfl) (hr j hji)

lemma record_iff_eq_prefixMax {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    record p i ↔ prefixMax p i = (p i).val := by
  constructor
  · exact prefixMax_eq_at_record p i
  · intro he j hji
    have hle := val_le_prefixMax p i j hji.le
    have hneq : p j ≠ p i := fun hh => (ne_of_lt hji) (p.injective hh)
    rw [he] at hle
    have hv : (p j).val ≠ (p i).val := fun hh => hneq (Fin.ext hh)
    change (p j).val < (p i).val
    exact lt_of_le_of_ne hle hv

lemma prefixMax_attained {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j, j ≤ i ∧ prefixMax p i = (p j).val := by
  let f (j : Fin n) := if j ≤ i then (p j).val else 0
  obtain ⟨j,hj,he⟩ := (Finset.univ : Finset (Fin n)).exists_mem_eq_sup
    ⟨i, Finset.mem_univ i⟩ f
  by_cases hji : j ≤ i
  · exact ⟨j,hji,by simpa only [prefixMax, f, if_pos hji] using he⟩
  · have hzero : prefixMax p i = 0 := by simpa only [prefixMax, f, if_neg hji] using he
    have hle := val_le_prefixMax p i i le_rfl
    refine ⟨i,le_rfl,?_⟩
    omega

lemma record_iff_new_max {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    record p i ↔ ∀ j, j < i → prefixMax p j < prefixMax p i := by
  constructor
  · intro hr j hji
    rw [prefixMax_eq_at_record p i hr]
    exact (record_iff_prefix_below p i).1 hr j hji
  · intro hr
    apply (record_iff_eq_prefixMax p i).2
    obtain ⟨j,hji,he⟩ := prefixMax_attained p i
    by_cases h : j = i
    · simpa only [h] using he
    · have hjlt : j < i := lt_of_le_of_ne hji h
      have hlt := hr j hjlt
      have hge := val_le_prefixMax p j j le_rfl
      omega

lemma no_smaller_nonrecord {n : ℕ} (p q : Equiv.Perm (Fin n)) (i : Fin n)
    (hq : avoids321 q)
    (hrec : ∀ j, record p j ↔ record q j)
    (hrecords : ∀ j, record p j → p j = q j)
    (hprior : ∀ j, j < i → p j = q j)
    (hni : ¬ record p i) : ¬ p i < q i := by
  intro hlt
  let j := q.symm (p i)
  have hqj : q j = p i := by simp [j]
  have hnj : ¬ record q j := by
    intro hqrec
    have hprec : record p j := (hrec j).2 hqrec
    have heq := hrecords j hprec
    have hpji : p j = p i := heq.trans hqj
    have hji : j = i := p.injective hpji
    exact hni (hji ▸ hprec)
  have hij : i < j := by
    rcases lt_trichotomy j i with hji | hji | hji
    · have hpji : p j = p i := (hprior j hji).trans hqj
      have he : j = i := p.injective hpji
      exact (ne_of_lt hji he).elim
    · have heqi : q i = p i := by simpa only [hji] using hqj
      exact (ne_of_lt hlt heqi.symm).elim
    · exact hji
  have hniq : ¬ record q i := fun hqi => hni ((hrec i).2 hqi)
  have hqinc := (avoids_iff_nonrecords q).1 hq i j hij hniq hnj
  rw [hqj] at hqinc
  exact (lt_asymm hlt) hqinc

lemma equal_of_equal_records {n : ℕ} (p q : Equiv.Perm (Fin n))
    (hp : avoids321 p) (hq : avoids321 q)
    (hrec : ∀ i, record p i ↔ record q i)
    (hrecords : ∀ i, record p i → p i = q i) : p = q := by
  have hall : ∀ k : ℕ, ∀ i : Fin n, i.val = k → p i = q i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases hir : record p i
      · exact hrecords i hir
      · have hprior : ∀ j, j < i → p j = q j := by
          intro j hji
          exact ih j.val (by simp only [Fin.lt_def] at hji; omega) j rfl
        have hniq : ¬ record q i := fun hqi => hir ((hrec i).2 hqi)
        have ha := no_smaller_nonrecord p q i hq hrec hrecords hprior hir
        have hb := no_smaller_nonrecord q p i hp (fun j => (hrec j).symm)
          (fun j hj => (hrecords j ((hrec j).2 hj)).symm)
          (fun j hj => (hprior j hj).symm) hniq
        exact le_antisymm (le_of_not_gt hb) (le_of_not_gt ha)
  ext i
  exact congrArg Fin.val (hall i.val i rfl)

lemma eq_of_equal_prefixMax {n : ℕ} (p q : Equiv.Perm (Fin n))
    (hp : avoids321 p) (hq : avoids321 q)
    (hmax : prefixMax p = prefixMax q) : p = q := by
  have hrecords : ∀ i, record p i ↔ record q i := by
    intro i
    rw [record_iff_new_max, record_iff_new_max]
    rw [hmax]
  have hvalues : ∀ i, record p i → p i = q i := by
    intro i hpi
    have hqi := (hrecords i).1 hpi
    apply Fin.ext
    calc
      (p i).val = prefixMax p i := (prefixMax_eq_at_record p i hpi).symm
      _ = prefixMax q i := congrFun hmax i
      _ = (q i).val := prefixMax_eq_at_record q i hqi
  exact equal_of_equal_records p q hp hq hrecords hvalues

structure Envelope (n : ℕ) where
  cap : Fin n → Fin n
  mono : Monotone cap
  above : ∀ i, i ≤ cap i

noncomputable def envelope {n : ℕ} (p : Equiv.Perm (Fin n)) : Envelope n where
  cap i := ⟨prefixMax p i, prefixMax_lt p i⟩
  mono := by
    intro i j hij
    exact prefixMax_monotone p hij
  above := by
    intro i
    exact index_le_prefixMax p i

lemma envelope_injective (n : ℕ) :
    Function.Injective (fun p : {p : Equiv.Perm (Fin n) // avoids321 p} => envelope p.val) := by
  intro p q he
  have hmax : prefixMax p.val = prefixMax q.val := by
    funext i
    exact congrArg (fun e : Envelope n => (e.cap i).val) he
  apply Subtype.ext
  exact eq_of_equal_prefixMax p.val q.val p.property q.property hmax

def rise {n : ℕ} (e : Envelope n) (i : Fin n) : Prop :=
  ∀ j, j < i → e.cap j < e.cap i

lemma rise_injective {n : ℕ} (e : Envelope n) (i j : Fin n)
    (hi : rise e i) (hj : rise e j) (he : e.cap i = e.cap j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((ne_of_lt (hj i hij)) he).elim
  · exact hij
  · exact ((ne_of_lt (hi j hij)) he.symm).elim

noncomputable def risePositions {n : ℕ} (e : Envelope n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (rise e)

noncomputable def riseValues {n : ℕ} (e : Envelope n) : Finset (Fin n) := by
  classical
  exact (risePositions e).image e.cap

lemma riseValues_card {n : ℕ} (e : Envelope n) :
    (riseValues e).card = (risePositions e).card := by
  classical
  unfold riseValues
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  have hi' : rise e i := (Finset.mem_filter.mp hi).2
  have hj' : rise e j := (Finset.mem_filter.mp hj).2
  exact rise_injective e i j hi' hj' he

lemma riseComplements_card {n : ℕ} (e : Envelope n) :
    ((risePositions e)ᶜ).card = ((riseValues e)ᶜ).card := by
  classical
  simp only [Finset.card_compl, Fintype.card_fin, riseValues_card]

noncomputable def complementOrderIso {n : ℕ} (e : Envelope n) :
    {i : Fin n // i ∈ (risePositions e)ᶜ} ≃o {i : Fin n // i ∈ (riseValues e)ᶜ} := by
  classical
  let A := (risePositions e)ᶜ
  let B := (riseValues e)ᶜ
  have h : B.card = A.card := (riseComplements_card e).symm
  exact (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin h)

noncomputable def riseOrderIso {n : ℕ} (e : Envelope n) :
    {i : Fin n // i ∈ risePositions e} ≃o {i : Fin n // i ∈ riseValues e} := by
  classical
  let A := risePositions e
  let B := riseValues e
  have h : B.card = A.card := riseValues_card e
  exact (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin h)

instance (n : ℕ) (p : Equiv.Perm (Fin n)) : Decidable (avoids321 p) := by
  unfold avoids321
  infer_instance
instance (n : ℕ) (p : Equiv.Perm (Fin n)) : Decidable (occurs p) := by
  unfold occurs
  infer_instance

def smallCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => avoids321 p ∧ ¬ occurs p)).card

theorem small_zero : smallCount 0 = 1 := by decide
theorem small_one : smallCount 1 = 1 := by decide
theorem small_two : smallCount 2 = 1 := by decide
theorem small_three : smallCount 3 = 3 := by decide
theorem small_four : smallCount 4 = 13 := by decide

lemma smallCount_eq_card (n : ℕ) : smallCount n =
    Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬ occurs p} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

noncomputable def capRiseIso {n : ℕ} (e : Envelope n) :
    {i : Fin n // i ∈ risePositions e} ≃o {i : Fin n // i ∈ riseValues e} := by
  classical
  let f (i : {i : Fin n // i ∈ risePositions e}) : {i : Fin n // i ∈ riseValues e} :=
    ⟨e.cap i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  have hm : StrictMono f := by
    intro i j hij
    have hj : rise e j.val := (Finset.mem_filter.mp j.property).2
    exact hj i.val hij
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp y.property
    refine ⟨⟨i,hi⟩,?_⟩
    exact Subtype.ext he
  exact hm.orderIsoOfSurjective f hs

lemma riseOrderIso_apply {n : ℕ} (e : Envelope n) (i : {i : Fin n // i ∈ risePositions e}) :
    (riseOrderIso e i).val = e.cap i.val := by
  have he : riseOrderIso e = capRiseIso e := Subsingleton.elim _ _
  rw [he]
  rfl

noncomputable def rebuild {n : ℕ} (e : Envelope n) : Equiv.Perm (Fin n) := by
  classical
  let a : {i : Fin n // i ∉ risePositions e} ≃ {i : Fin n // i ∈ (risePositions e)ᶜ} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  let b : {i : Fin n // i ∉ riseValues e} ≃ {i : Fin n // i ∈ (riseValues e)ᶜ} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  let c := a.trans ((complementOrderIso e).toEquiv.trans b.symm)
  exact Equiv.subtypeCongr (capRiseIso e).toEquiv c

lemma rise_prefix_image {n : ℕ} (e : Envelope n) (i : Fin n) :
    ((risePositions e).filter (fun j => j ≤ i)).image e.cap =
      (riseValues e).filter (fun v => v ≤ e.cap i) := by
  classical
  unfold riseValues
  ext v
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j,⟨hj,hji⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,e.mono hji⟩
  · rintro ⟨⟨j,hj,rfl⟩,hvi⟩
    have hji : j ≤ i := by
      by_contra hn
      have hij : i < j := lt_of_not_ge hn
      have hjrise : rise e j := (Finset.mem_filter.mp hj).2
      exact (not_lt_of_ge hvi) (hjrise i hij)
    exact ⟨j,⟨hj,hji⟩,rfl⟩

lemma rise_prefix_card {n : ℕ} (e : Envelope n) (i : Fin n) :
    ((risePositions e).filter (fun j => j ≤ i)).card =
      ((riseValues e).filter (fun v => v ≤ e.cap i)).card := by
  classical
  rw [← rise_prefix_image]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have ha' : rise e a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hb' : rise e b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  exact rise_injective e a b ha' hb' he

lemma nonrise_prefix_card_le {n : ℕ} (e : Envelope n) (i : Fin n) :
    (((risePositions e)ᶜ).filter (fun j => j ≤ i)).card ≤
      (((riseValues e)ᶜ).filter (fun v => v ≤ e.cap i)).card := by
  classical
  let R := risePositions e
  let V := riseValues e
  have hp := rise_prefix_card e i
  change (R.filter (fun j => j ≤ i)).card = (V.filter (fun v => v ≤ e.cap i)).card at hp
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Iic i) (fun j => j ∈ R)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Iic (e.cap i)) (fun j => j ∈ V)
  have a : (Finset.Iic i).filter (fun j => j ∈ R) = R.filter (fun j => j ≤ i) := by
    ext j; simp [and_comm]
  have b : (Finset.Iic i).filter (fun j => j ∉ R) = (Rᶜ).filter (fun j => j ≤ i) := by
    ext j; simp [and_comm]
  have c : (Finset.Iic (e.cap i)).filter (fun j => j ∈ V) = V.filter (fun j => j ≤ e.cap i) := by
    ext j; simp [and_comm]
  have d : (Finset.Iic (e.cap i)).filter (fun j => j ∉ V) = (Vᶜ).filter (fun j => j ≤ e.cap i) := by
    ext j; simp [and_comm]
  rw [a,b] at h1
  rw [c,d] at h2
  simp only [Fin.card_Iic] at h1 h2
  have hi := e.above i
  change i.val ≤ (e.cap i).val at hi
  change ((Rᶜ).filter (fun j => j ≤ i)).card ≤ ((Vᶜ).filter (fun j => j ≤ e.cap i)).card
  omega

lemma orderIso_prefix_card {n : ℕ} (A B : Finset (Fin n)) (E : A ≃o B) (i : A) :
    (A.filter (fun x => x ≤ i.val)).card =
      (B.filter (fun y => y ≤ (E i).val)).card := by
  classical
  refine Finset.card_bij (fun x hx => (E ⟨x,(Finset.mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
  · intro x hx
    have hxle : (⟨x,(Finset.mem_filter.mp hx).1⟩ : A) ≤ i := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨(E ⟨x,(Finset.mem_filter.mp hx).1⟩).property, E.monotone hxle⟩
  · intro x hx y hy he
    have he' : E ⟨x,(Finset.mem_filter.mp hx).1⟩ = E ⟨y,(Finset.mem_filter.mp hy).1⟩ := Subtype.ext he
    exact congrArg Subtype.val (E.injective he')
  · intro y hy
    let yy : B := ⟨y,(Finset.mem_filter.mp hy).1⟩
    let xx : A := E.symm yy
    have hyle : yy ≤ E i := (Finset.mem_filter.mp hy).2
    have hxle : xx ≤ i := by
      apply (E.le_iff_le).1
      simpa [xx] using hyle
    have hx : xx.val ∈ A.filter (fun x => x ≤ i.val) := Finset.mem_filter.mpr ⟨xx.property,hxle⟩
    refine ⟨xx.val,hx,?_⟩
    change (E xx).val = y
    simp [xx,yy]

lemma rebuild_of_rise {n : ℕ} (e : Envelope n) (i : Fin n) (hi : i ∈ risePositions e) :
    rebuild e i = e.cap i := by
  classical
  simp [rebuild, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi, capRiseIso] <;> rfl

lemma rebuild_of_nonrise {n : ℕ} (e : Envelope n) (i : Fin n) (hi : i ∉ risePositions e) :
    rebuild e i = (complementOrderIso e ⟨i, by simpa using hi⟩).val := by
  classical
  simp [rebuild, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hi] <;> rfl

lemma complement_image_le_cap {n : ℕ} (e : Envelope n) (i : Fin n)
    (hi : i ∉ risePositions e) :
    (complementOrderIso e ⟨i, by simpa using hi⟩).val ≤ e.cap i := by
  classical
  let A := (risePositions e)ᶜ
  let B := (riseValues e)ᶜ
  let ii : A := ⟨i, by simpa [A] using hi⟩
  let x : B := complementOrderIso e ii
  have hcard := nonrise_prefix_card_le e i
  change (A.filter (fun j => j ≤ i)).card ≤ (B.filter (fun v => v ≤ e.cap i)).card at hcard
  have heq := orderIso_prefix_card A B (complementOrderIso e) ii
  change (A.filter (fun j => j ≤ i)).card = (B.filter (fun v => v ≤ x.val)).card at heq
  by_contra hn
  have hlt : e.cap i < x.val := lt_of_not_ge hn
  have hsub : B.filter (fun v => v ≤ e.cap i) ⊆ B.filter (fun v => v ≤ x.val) := by
    intro v hv
    obtain ⟨hvB,hvle⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvB,le_trans hvle hlt.le⟩
  have hmem : x.val ∈ B.filter (fun v => v ≤ x.val) :=
    Finset.mem_filter.mpr ⟨x.property,le_rfl⟩
  have hnot : x.val ∉ B.filter (fun v => v ≤ e.cap i) := by
    simp only [Finset.mem_filter, not_and]
    intro _ hxle
    exact (not_le_of_gt hlt) hxle
  have hstrict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨x.val,hmem,hnot⟩)
  omega

lemma rebuild_le_cap {n : ℕ} (e : Envelope n) (i : Fin n) : rebuild e i ≤ e.cap i := by
  classical
  by_cases hi : i ∈ risePositions e
  · rw [rebuild_of_rise e i hi]
  · rw [rebuild_of_nonrise e i hi]
    exact complement_image_le_cap e i hi

lemma prior_rise_same_cap {n : ℕ} (e : Envelope n) (i : Fin n) :
    ∃ j, j ≤ i ∧ rise e j ∧ e.cap j = e.cap i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≤ i ∧ e.cap j = e.cap i)
  have hi : i ∈ S := by simp [S]
  let j := S.min' ⟨i,hi⟩
  have hj := Finset.min'_mem S ⟨i,hi⟩
  have hjle : j ≤ i := (Finset.mem_filter.mp hj).2.1
  have hjeq : e.cap j = e.cap i := (Finset.mem_filter.mp hj).2.2
  refine ⟨j,hjle,?_,hjeq⟩
  intro k hkj
  have hle := e.mono hkj.le
  apply lt_of_le_of_ne hle
  intro heq
  have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hkj.le hjle, heq.trans hjeq⟩
  have hmin := Finset.min'_le S k hk
  exact (not_le_of_gt hkj) hmin

lemma rebuild_prefixMax {n : ℕ} (e : Envelope n) (i : Fin n) :
    prefixMax (rebuild e) i = (e.cap i).val := by
  classical
  apply le_antisymm
  · unfold prefixMax
    apply Finset.sup_le
    intro j hj
    by_cases hji : j ≤ i
    · simp only [if_pos hji]
      exact le_trans (rebuild_le_cap e j) (e.mono hji)
    · simp only [if_neg hji, zero_le]
  · obtain ⟨j,hji,hjr,hjeq⟩ := prior_rise_same_cap e i
    have hjmem : j ∈ risePositions e := by simp [risePositions, hjr]
    have hl := val_le_prefixMax (rebuild e) i j hji
    rw [rebuild_of_rise e j hjmem, hjeq] at hl
    exact hl

lemma rebuild_record_iff {n : ℕ} (e : Envelope n) (i : Fin n) :
    record (rebuild e) i ↔ rise e i := by
  rw [record_iff_new_max]
  unfold rise
  constructor
  · intro hr j hji
    have hh := hr j hji
    rw [rebuild_prefixMax e j, rebuild_prefixMax e i] at hh
    exact hh
  · intro hr j hji
    rw [rebuild_prefixMax e j, rebuild_prefixMax e i]
    exact hr j hji

lemma rebuild_avoids {n : ℕ} (e : Envelope n) : avoids321 (rebuild e) := by
  classical
  apply (avoids_iff_nonrecords (rebuild e)).2
  intro i j hij hni hnj
  have hi : i ∉ risePositions e := by
    simp only [risePositions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hr => hni ((rebuild_record_iff e i).2 hr)
  have hj : j ∉ risePositions e := by
    simp only [risePositions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hr => hnj ((rebuild_record_iff e j).2 hr)
  rw [rebuild_of_nonrise e i hi, rebuild_of_nonrise e j hj]
  exact (complementOrderIso e).strictMono hij

lemma Envelope.ext {n : ℕ} (a b : Envelope n) (h : a.cap = b.cap) : a = b := by
  cases a; cases b; simp_all

lemma envelope_rebuild {n : ℕ} (e : Envelope n) : envelope (rebuild e) = e := by
  apply Envelope.ext
  funext i
  apply Fin.ext
  exact rebuild_prefixMax e i

noncomputable def envelopeEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // avoids321 p} ≃ Envelope n where
  toFun p := envelope p.val
  invFun e := ⟨rebuild e, rebuild_avoids e⟩
  left_inv p := by
    apply envelope_injective n
    exact envelope_rebuild (envelope p.val)
  right_inv := envelope_rebuild

end Mesh443



































namespace EnvelopeRec

structure Envelope (n : ℕ) where
  cap : Fin n → Fin n
  mono : Monotone cap
  above : ∀ i, i ≤ cap i

noncomputable def fixedPositions {n : ℕ} (e : Envelope (n+1)) : Finset (Fin (n+1)) := by
  classical
  exact Finset.univ.filter (fun i => e.cap i = i)

lemma last_fixed {n : ℕ} (e : Envelope (n+1)) : e.cap (Fin.last n) = Fin.last n := by
  apply Fin.ext
  have h := e.above (Fin.last n)
  have hlt := (e.cap (Fin.last n)).isLt
  simp only [Fin.le_def, Fin.val_last] at h ⊢
  omega

lemma fixed_nonempty {n : ℕ} (e : Envelope (n+1)) : (fixedPositions e).Nonempty := by
  classical
  exact ⟨Fin.last n, by simp [fixedPositions, last_fixed]⟩

noncomputable def pivot {n : ℕ} (e : Envelope (n+1)) : Fin (n+1) :=
  (fixedPositions e).min' (fixed_nonempty e)

lemma pivot_fixed {n : ℕ} (e : Envelope (n+1)) : e.cap (pivot e) = pivot e := by
  classical
  have h := Finset.min'_mem (fixedPositions e) (fixed_nonempty e)
  exact (Finset.mem_filter.mp h).2

lemma above_before_pivot {n : ℕ} (e : Envelope (n+1)) (i : Fin (n+1))
    (hi : i < pivot e) : i < e.cap i := by
  classical
  have hle := e.above i
  apply lt_of_le_of_ne hle
  intro he
  have him : i ∈ fixedPositions e := by simp [fixedPositions, he.symm]
  have hm := Finset.min'_le (fixedPositions e) i him
  exact (not_le_of_gt hi) hm

noncomputable def left {n : ℕ} (e : Envelope (n+1)) : Envelope (pivot e).val where
  cap k := ⟨(e.cap ⟨k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩).val - 1, by
    have hk : (⟨k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩ : Fin (n+1)) < pivot e := by
      simp only [Fin.lt_def]; exact k.isLt
    have hlt := above_before_pivot e _ hk
    have hle := e.mono hk.le
    rw [pivot_fixed e] at hle
    simp only [Fin.lt_def] at hlt
    simp only [Fin.le_def] at hle
    omega⟩
  mono := by
    intro x y hxy
    have h := e.mono (show (⟨x.val, by have := x.isLt; have := (pivot e).isLt; omega⟩ : Fin (n+1)) ≤
        ⟨y.val, by have := y.isLt; have := (pivot e).isLt; omega⟩ from hxy)
    simp only [Fin.le_def] at h ⊢
    omega
  above := by
    intro k
    have hk : (⟨k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩ : Fin (n+1)) < pivot e := by
      simp only [Fin.lt_def]; exact k.isLt
    have h := above_before_pivot e _ hk
    simp only [Fin.lt_def] at h
    simp only [Fin.le_def]
    omega

noncomputable def right {n : ℕ} (e : Envelope (n+1)) : Envelope (n - (pivot e).val) where
  cap k := ⟨(e.cap ⟨(pivot e).val + 1 + k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩).val - ((pivot e).val + 1), by
    have h := (e.cap ⟨(pivot e).val + 1 + k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩).isLt
    have ha := e.above ⟨(pivot e).val + 1 + k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩
    simp only [Fin.le_def] at ha
    omega⟩
  mono := by
    intro x y hxy
    have h := e.mono (show (⟨(pivot e).val + 1 + x.val, by have := x.isLt; have := (pivot e).isLt; omega⟩ : Fin (n+1)) ≤
        ⟨(pivot e).val + 1 + y.val, by have := y.isLt; have := (pivot e).isLt; omega⟩ from by simp only [Fin.le_def] at *; omega)
    simp only [Fin.le_def] at h ⊢
    omega
  above := by
    intro k
    have h := e.above ⟨(pivot e).val + 1 + k.val, by have := k.isLt; have := (pivot e).isLt; omega⟩
    simp only [Fin.le_def] at h ⊢
    omega

end EnvelopeRec

namespace EnvelopeRec

def spliceCap {n : ℕ} (j : Fin (n+1)) (L : Envelope j.val)
    (R : Envelope (n-j.val)) (x : Fin (n+1)) : Fin (n+1) :=
  if h : x.val < j.val then
    ⟨(L.cap ⟨x.val,h⟩).val + 1, by have := (L.cap ⟨x.val,h⟩).isLt; have := j.isLt; omega⟩
  else if hx : x.val = j.val then j
  else
    ⟨j.val + 1 + (R.cap ⟨x.val-(j.val+1), by have := x.isLt; have := j.isLt; omega⟩).val,
      by have := (R.cap ⟨x.val-(j.val+1), by have := x.isLt; have := j.isLt; omega⟩).isLt
         have := j.isLt; omega⟩

lemma splice_above {n : ℕ} (j : Fin (n+1)) (L : Envelope j.val)
    (R : Envelope (n-j.val)) (x : Fin (n+1)) : x ≤ spliceCap j L R x := by
  by_cases hx : x.val < j.val
  · have h := L.above ⟨x.val,hx⟩
    simp only [Fin.le_def] at h ⊢
    simp only [spliceCap, dif_pos hx]
    omega
  · by_cases he : x.val = j.val
    · simp only [Fin.le_def]
      simp [spliceCap, hx, he]
    · have h := R.above ⟨x.val-(j.val+1), by have := x.isLt; have := j.isLt; omega⟩
      simp only [Fin.le_def] at h ⊢
      simp only [spliceCap, dif_neg hx, dif_neg he]
      omega

end EnvelopeRec

namespace EnvelopeRec
lemma splice_mono {n : ℕ} (j : Fin (n+1)) (L : Envelope j.val)
    (R : Envelope (n-j.val)) : Monotone (spliceCap j L R) := by
  intro x y hxy
  by_cases hx : x.val < j.val
  · by_cases hy : y.val < j.val
    · have hm := L.mono (show (⟨x.val,hx⟩ : Fin j.val) ≤ ⟨y.val,hy⟩ from hxy)
      simp only [Fin.le_def] at hm ⊢
      simp only [spliceCap, dif_pos hx, dif_pos hy]
      omega
    · by_cases hyj : y.val = j.val
      · have hb := (L.cap ⟨x.val,hx⟩).isLt
        simp only [Fin.le_def]
        simp only [spliceCap, dif_pos hx, dif_neg hy, dif_pos hyj]
        omega
      · have hb := (L.cap ⟨x.val,hx⟩).isLt
        simp only [Fin.le_def]
        simp only [spliceCap, dif_pos hx, dif_neg hy, dif_neg hyj]
        omega
  · by_cases hxj : x.val = j.val
    · by_cases hy : y.val < j.val
      · simp only [Fin.le_def] at hxy
        omega
      · by_cases hyj : y.val = j.val
        · simp only [Fin.le_def]
          simp only [spliceCap, dif_neg hx, dif_neg hy, dif_pos hxj, dif_pos hyj]
          exact le_rfl
        · simp only [Fin.le_def]
          simp only [spliceCap, dif_neg hx, dif_neg hy, dif_pos hxj, dif_neg hyj]
          omega
    · by_cases hy : y.val < j.val
      · simp only [Fin.le_def] at hxy
        omega
      · by_cases hyj : y.val = j.val
        · simp only [Fin.le_def] at hxy
          omega
        · let a : Fin (n-j.val) := ⟨x.val-(j.val+1), by have := x.isLt; have := j.isLt; omega⟩
          let b : Fin (n-j.val) := ⟨y.val-(j.val+1), by have := y.isLt; have := j.isLt; omega⟩
          have hab : a ≤ b := by simp only [Fin.le_def, a, b] at *; omega
          have hm := R.mono hab
          simp only [Fin.le_def] at hm ⊢
          simp only [spliceCap, dif_neg hx, dif_neg hy, dif_neg hxj, dif_neg hyj]
          change j.val + 1 + (R.cap a).val ≤ j.val + 1 + (R.cap b).val
          omega

noncomputable def splice {n : ℕ} (j : Fin (n+1)) (L : Envelope j.val)
    (R : Envelope (n-j.val)) : Envelope (n+1) where
  cap := spliceCap j L R
  mono := splice_mono j L R
  above := splice_above j L R

end EnvelopeRec

namespace EnvelopeRec
lemma pivot_splice {n : ℕ} (j : Fin (n+1)) (L : Envelope j.val)
    (R : Envelope (n-j.val)) : pivot (splice j L R) = j := by
  classical
  let e := splice j L R
  have hj : j ∈ fixedPositions e := by
    simp [fixedPositions, e, splice, spliceCap]
  have hle : pivot e ≤ j := Finset.min'_le (fixedPositions e) j hj
  apply le_antisymm hle
  by_contra hn
  have hlt : pivot e < j := lt_of_not_ge hn
  have hp := pivot_fixed e
  have hl : (pivot e).val < j.val := hlt
  have ha := L.above ⟨(pivot e).val, hl⟩
  change spliceCap j L R (pivot e) = pivot e at hp
  have hpval := congrArg Fin.val hp
  simp only [spliceCap, dif_pos hl] at hpval
  simp only [Fin.le_def] at ha
  omega

end EnvelopeRec

namespace EnvelopeRec
lemma Envelope.ext {n : ℕ} (a b : Envelope n) (h : a.cap = b.cap) : a = b := by
  cases a; cases b; simp_all

instance (n : ℕ) : Finite (Envelope n) := Finite.of_injective Envelope.cap (fun a b h => Envelope.ext a b h)
noncomputable instance (n : ℕ) : Fintype (Envelope n) := Fintype.ofFinite _

lemma envelope_zero_card : Nat.card (Envelope 0) = 1 := by
  classical
  haveI : Unique (Envelope 0) :=
    { default := ⟨Fin.elim0, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
      uniq := by
        intro e
        apply Envelope.ext
        funext i
        exact Fin.elim0 i }
  exact Nat.card_unique

end EnvelopeRec

namespace EnvelopeRec
lemma splice_split {n : ℕ} (e : Envelope (n+1)) : splice (pivot e) (left e) (right e) = e := by
  apply Envelope.ext
  funext x
  apply Fin.ext
  by_cases hx : x.val < (pivot e).val
  · have hx' : x < pivot e := hx
    have ha := above_before_pivot e x hx'
    simp only [Fin.lt_def] at ha
    simp only [splice, spliceCap, dif_pos hx, left]
    have hxid : (⟨x.val, x.isLt⟩ : Fin (n+1)) = x := Fin.ext rfl
    rw [hxid]
    omega
  · by_cases he : x.val = (pivot e).val
    · have hxj : x = pivot e := Fin.ext he
      subst x
      simp [splice, spliceCap, pivot_fixed]
    · have hgt : (pivot e).val + 1 ≤ x.val := by omega
      have hindex : (⟨(pivot e).val + 1 + (x.val - ((pivot e).val + 1)),
          by have := x.isLt; have := (pivot e).isLt; omega⟩ : Fin (n+1)) = x := by
        apply Fin.ext
        change (pivot e).val + 1 + (x.val - ((pivot e).val + 1)) = x.val
        omega
      have hab := e.above x
      simp only [Fin.le_def] at hab
      simp only [splice, spliceCap, dif_neg hx, dif_neg he, right]
      rw [hindex]
      omega

end EnvelopeRec

namespace EnvelopeRec
noncomputable def split (n : ℕ) (e : Envelope (n+1)) :
    Σ j : Fin (n+1), Envelope j.val × Envelope (n - j.val) :=
  ⟨pivot e, left e, right e⟩

noncomputable def merge (n : ℕ) (z : Σ j : Fin (n+1), Envelope j.val × Envelope (n - j.val)) :
    Envelope (n+1) := splice z.1 z.2.1 z.2.2

lemma merge_injective (n : ℕ) : Function.Injective (merge n) := by
  rintro ⟨j,L,R⟩ ⟨k,L',R'⟩ heq
  have hp := congrArg pivot heq
  change pivot (splice j L R) = pivot (splice k L' R') at hp
  rw [pivot_splice, pivot_splice] at hp
  subst k
  have hs : splice j L R = splice j L' R' := heq
  have hl : L = L' := by
    apply Envelope.ext
    funext x
    apply Fin.ext
    let z : Fin (n+1) := ⟨x.val, by have := x.isLt; have := j.isLt; omega⟩
    have hz : z.val < j.val := x.isLt
    have hv := congrArg (fun e : Envelope (n+1) => (e.cap z).val) hs
    change (spliceCap j L R z).val = (spliceCap j L' R' z).val at hv
    simp only [spliceCap, dif_pos hz] at hv
    change (L.cap x).val + 1 = (L'.cap x).val + 1 at hv
    omega
  have hr : R = R' := by
    apply Envelope.ext
    funext x
    apply Fin.ext
    let z : Fin (n+1) := ⟨j.val + 1 + x.val, by have := x.isLt; have := j.isLt; omega⟩
    have hz : ¬ z.val < j.val := by simp only [z]; omega
    have hz' : z.val ≠ j.val := by simp only [z]; omega
    have hv := congrArg (fun e : Envelope (n+1) => (e.cap z).val) hs
    change (spliceCap j L R z).val = (spliceCap j L' R' z).val at hv
    simp only [spliceCap, dif_neg hz, dif_neg hz', z, Nat.add_sub_cancel_left] at hv
    change j.val + 1 + (R.cap x).val = j.val + 1 + (R'.cap x).val at hv
    omega
  subst L'
  subst R'
  rfl

lemma merge_surjective (n : ℕ) : Function.Surjective (merge n) := by
  intro e
  exact ⟨split n e, splice_split e⟩

noncomputable def recurrenceEquiv (n : ℕ) :
    Envelope (n+1) ≃ (Σ j : Fin (n+1), Envelope j.val × Envelope (n - j.val)) :=
  (Equiv.ofBijective (merge n) ⟨merge_injective n, merge_surjective n⟩).symm

lemma card_succ (n : ℕ) :
    Nat.card (Envelope (n+1)) = ∑ j : Fin (n+1),
      Nat.card (Envelope j.val) * Nat.card (Envelope (n-j.val)) := by
  classical
  rw [Nat.card_congr (recurrenceEquiv n)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod]

theorem card_eq_catalan (n : ℕ) : Nat.card (Envelope n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using envelope_zero_card
    | succ n =>
      rw [card_succ, catalan_succ]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j.val (by have := j.isLt; omega), ih (n-j.val) (by omega)]

end EnvelopeRec

namespace Integration
noncomputable def envBridge (n : ℕ) : Mesh443.Envelope n ≃ EnvelopeRec.Envelope n where
  toFun e := ⟨e.cap, e.mono, e.above⟩
  invFun e := ⟨e.cap, e.mono, e.above⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

lemma avoiders_catalan (n : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) // Mesh443.avoids321 p} = catalan n := by
  calc
    _ = Nat.card (Mesh443.Envelope n) := Nat.card_congr (Mesh443.envelopeEquiv n)
    _ = Nat.card (EnvelopeRec.Envelope n) := Nat.card_congr (envBridge n)
    _ = catalan n := EnvelopeRec.card_eq_catalan n
end Integration

theorem OMA.solution : type_of% @OMA.S_oeis_a289654.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Nat.card {p : Equiv.Perm (Fin 0) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = 1
    rw [← Mesh443.smallCount_eq_card]; exact Mesh443.small_zero
  · change Nat.card {p : Equiv.Perm (Fin 1) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = 1
    rw [← Mesh443.smallCount_eq_card]; exact Mesh443.small_one
  · change Nat.card {p : Equiv.Perm (Fin 2) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = 1
    rw [← Mesh443.smallCount_eq_card]; exact Mesh443.small_two
  · change Nat.card {p : Equiv.Perm (Fin 3) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = 3
    rw [← Mesh443.smallCount_eq_card]; exact Mesh443.small_three
  · change Nat.card {p : Equiv.Perm (Fin 4) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = 13
    rw [← Mesh443.smallCount_eq_card]; exact Mesh443.small_four
  · intro n hn
    change Nat.card {p : Equiv.Perm (Fin n) // Mesh443.avoids321 p ∧ ¬ Mesh443.occurs p} = catalan n - 2
    rw [Mesh443.avoiding_count n hn, Integration.avoiders_catalan]
