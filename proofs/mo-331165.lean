import OMAStatements.S_mo_331165

open OMA.S_mo_331165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331165.main) := by
  intro h
  obtain ⟨a, e⟩ := h (fun _ => 1) (fun _ => Pi.single 0 1) (differentiable_const _)
    (fun _ => zero_lt_one) (differentiable_const _) (by simp [divField, coordDeriv, current]) 0
  simpa [grad, coordDeriv] using congrFun e (0 : Fin 3)
