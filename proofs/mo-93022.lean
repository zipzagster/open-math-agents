import OMAStatements.S_mo_93022
import Mathlib

open OMA.S_mo_93022

private def tr (b : Fin 2) : Fin 5 → Fin 5 := if b = 0 then ![3, 4, 2, 0, 1] else ![4, 2, 1, 0, 3]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93022.main) := by
  intro h
  have hstr : Strong tr := fun p q => by
    obtain ⟨k, f, hf⟩ := (by decide +kernel : ∀ p q : Fin 5, ∃ (k : Fin 5) (f : Fin k → Fin 2), run tr (List.ofFn f) p = q) p q
    exact ⟨List.ofFn f, hf⟩
  have hlong : Connecting (run tr [0, 1, 0, 1, 1, 1]) := fun p q hpq => by
    obtain ⟨k, hk, he⟩ := (by decide : ∀ p q : Fin 5, p ≠ q → ∃ k : Fin 5, 0 < k.1 ∧ (run tr [0, 1, 0, 1, 1, 1])^[k.1] p = q) p q hpq
    exact ⟨k.1, hk, .inl he⟩
  obtain ⟨v, hv, hc⟩ := h 5 2 (by decide) tr hstr ⟨_, hlong⟩
  have hv' : v = List.ofFn v.get := (List.ofFn_get v).symm
  let k : Fin 5 := ⟨v.length, by omega⟩
  obtain ⟨tag, hinv, p, q, hdif⟩ := (by decide +kernel :
    ∀ (k : Fin 5) (f : Fin k → Fin 2), ∃ tag : Fin 5 → Bool,
      (∀ i, tag (run tr (List.ofFn f) i) = tag i) ∧ ∃ p q, tag p ≠ tag q) k (v.get ∘ Fin.cast rfl)
  rw [show List.ofFn (v.get ∘ Fin.cast rfl) = v from hv'.symm] at hinv
  have keep (m : ℕ) (s : Fin 5) : tag ((run tr v)^[m] s) = tag s := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hinv, ih]
  obtain ⟨m, -, hm | hm⟩ := hc p q fun e => hdif (congrArg tag e)
  · exact hdif ((keep m p).symm.trans (congrArg tag hm))
  · exact hdif ((congrArg tag hm).symm.trans (keep m q))
