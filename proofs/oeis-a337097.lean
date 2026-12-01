import OMAStatements.S_oeis_a337097

open OMA.S_oeis_a337097

private theorem length_valid (start : ℕ) (used : List ℕ) :
    2 ≤ nextLength start used ∧ blockSum start (nextLength start used) ∉ used := by
  have hne : {len | 2 ≤ len ∧ blockSum start len ∉ used}.Nonempty := by
    let len := used.sum + 2
    refine ⟨len, by dsimp [len]; omega, ?_⟩
    intro h
    have hle := List.le_sum_of_mem h
    have hlarge : len ≤ blockSum start len := by
      unfold blockSum
      calc
        len = len * 1 := by simp
        _ ≤ len * (2 * start + len) := Nat.mul_le_mul_left _ (by dsimp [len]; omega)
    dsimp [len] at hle hlarge
    omega
  exact Nat.sInf_mem hne

private theorem index_le_start (n : ℕ) : n ≤ (state n).1 := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have h := (length_valid (state n).1 (state n).2).1
    change n + 1 ≤ (state n).1 + nextLength (state n).1 (state n).2
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a337097.main := by
  refine ⟨fun n => length_valid _ _, ?_⟩
  intro i
  have hex : ∃ j, i < (state j).1 :=
    ⟨i + 1, by have := index_le_start (i + 1); omega⟩
  let j := Nat.find hex
  have hj : i < (state j).1 := Nat.find_spec hex
  cases he : j with
  | zero => simp [he, state] at hj
  | succ n =>
    refine ⟨n, ?_, by simpa [he] using hj⟩
    have hlt : n < Nat.find hex := by change n < j; omega
    exact Nat.le_of_not_gt (Nat.find_min hex hlt)
