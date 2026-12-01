import OMAStatements.S_mo_393748
import Mathlib

open OMA.S_mo_393748

theorem OMA.solution : type_of% @OMA.S_mo_393748.main := by
  have h1 : ∑ π : Equiv.Perm (Fin 1), maxcyc π = 1 := by decide +kernel
  have h2 : ∑ π : Equiv.Perm (Fin 2), maxcyc π = 3 := by decide +kernel
  have h3 : ∑ π : Equiv.Perm (Fin 3), maxcyc π = 13 := by decide +kernel
  have h4 : ∑ π : Equiv.Perm (Fin 4), maxcyc π = 67 := by decide +kernel
  have h5 : ∑ π : Equiv.Perm (Fin 5), maxcyc π = 411 := by decide +kernel
  rw [h1, h2, h3, h4, h5]
  norm_num [Nat.factorial]
