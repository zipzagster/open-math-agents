import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2

-- Step H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2
-- Credit: @theopavlove

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2.H1 := by
  intro p n j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
