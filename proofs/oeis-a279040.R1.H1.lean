import OMAReductions.R_oeis_a279040_R1
import Mathlib

-- Step oeis-a279040.R1.H1: hypothesis H1 of reduction oeis-a279040.R1
-- Credit: @ehsanmok (witness 251611 + 523 and the bound below); shortened by @borkchop.

open OMA.S_oeis_a279040

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a279040_R1.H1 := by
  show T 503222
  refine ⟨251611, 523, by norm_num, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  rintro q ⟨hq, hq2⟩
  by_contra h
  have hq3 : q < 523 := by omega
  have hq4 : (503222 - q).Prime := by simpa using hq2
  interval_cases q <;> (try norm_num at hq) <;> norm_num at hq4
