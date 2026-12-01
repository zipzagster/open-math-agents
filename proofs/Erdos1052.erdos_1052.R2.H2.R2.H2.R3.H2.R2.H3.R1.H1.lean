import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R2.H3.R1.H1
-- Credit: @dogaozden

open scoped BigOperators ArithmeticFunction.Omega Classical
open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2_H3_R1.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
