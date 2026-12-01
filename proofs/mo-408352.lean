import OMAStatements.S_mo_408352
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

open OMA.S_mo_408352

private def press (b : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | 1 => 1 - b 0
  | i + 2 => press b i + (1 - b (i + 1))

private theorem press_odd (b : ℕ → ZMod 2) (k : ℕ) :
    press b (2 * k + 1) = ((k + 1 : ℕ) : ZMod 2) - evenParity (2 * k + 1) b := by
  induction k with
  | zero => simp [press, evenParity]
  | succ k ih =>
    have h : evenParity ((2 * k + 1) + 2) b =
        evenParity (2 * k + 1) b + b (2 * k + 1 + 1) := by
      unfold evenParity
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show (2 * k + 1 + 1) % 2 = 0 by omega]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, press, ih, h]
    push_cast
    abel

private theorem finish : ∀ x u : ZMod 2, x + u + (u + (1 - x)) = 1 := by
  decide +kernel

private theorem reachable_of_end (b : ℕ → ZMod 2) (L : ℕ) (hL : press b L = 0) :
    reachable L b := by
  refine ⟨press b, ?_⟩
  intro i hi
  have hr : (if i + 1 < L then press b (i + 1) else 0) = press b (i + 1) := by
    split
    · rfl
    · rw [show i + 1 = L by omega, hL]
  rw [hr]
  cases i with
  | zero => simp [press]
  | succ i =>
    simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, press] using
      finish (b (i + 1)) (press b i)

theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  have two : (2 : ZMod 2) = 0 := by decide
  constructor
  · intro n b h
    have hL : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
    rw [← hL] at h ⊢
    apply reachable_of_end
    rw [press_odd, h]
    push_cast
    simp [two]
  · intro n b h
    have hL : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
    rw [← hL] at h ⊢
    apply reachable_of_end
    rw [press_odd, h]
    push_cast
    simp [two, ← two_mul]
