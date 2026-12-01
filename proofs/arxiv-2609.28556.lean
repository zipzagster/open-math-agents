import OMAStatements.S_arxiv_2609_28556
import Mathlib

open OMA.S_arxiv_2609_28556

namespace S4W5

lemma key {a b : ℕ} {MA : SimpleGraph (Fin a)} {MB : SimpleGraph (Fin b)}
    (hA : IsMatchingGraph MA) (hB : IsMatchingGraph MB) {x y z : Fin a ⊕ Fin b}
    (hxy : (bipartitePlus MA MB).Adj x y) (hxz : (bipartitePlus MA MB).Adj x z)
    (hy : x.isLeft = y.isLeft) (hz : x.isLeft = z.isLeft) : y = z := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [bipartitePlus] at hxy hxz hy hz ⊢
  · exact hA _ _ _ hxy hxz
  · exact hB _ _ _ hxy hxz

lemma wa (i : Fin 4) : wheelFive.Adj none (some i) := by
  simp [wheelFive]

lemma wb (i : Fin 4) : wheelFive.Adj (some i) (some (i + 1)) := by
  rw [wheelFive, SimpleGraph.fromRel_adj]
  fin_cases i <;> decide

lemma wc (i : Fin 4) : wheelFive.Adj (some (i + 1)) (some i) := (wb i).symm

end S4W5

open S4W5 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28556.main := by
  intro a b _ MA MB hA hB ⟨f⟩
  have adj := fun {u v} (h : wheelFive.Adj u v) => f.toHom.map_adj h
  have inj := f.injective
  have K := fun {x y z} (h1 : wheelFive.Adj x y) (h2 : wheelFive.Adj x z)
      (e1 : (f x).isLeft = (f y).isLeft) (e2 : (f x).isLeft = (f z).isLeft) =>
    (show y = z from inj (key hA hB (adj h1) (adj h2) e1 e2))
  cases h : (f none).isLeft <;> cases h0 : (f (some 0)).isLeft <;>
    cases h1 : (f (some 1)).isLeft <;> cases h2 : (f (some 2)).isLeft <;>
    cases h3 : (f (some 3)).isLeft <;>
    first
    | exact absurd (K (wa 0) (wa 1) (h.trans h0.symm) (h.trans h1.symm)) (by decide)
    | exact absurd (K (wa 0) (wa 2) (h.trans h0.symm) (h.trans h2.symm)) (by decide)
    | exact absurd (K (wa 0) (wa 3) (h.trans h0.symm) (h.trans h3.symm)) (by decide)
    | exact absurd (K (wa 1) (wa 2) (h.trans h1.symm) (h.trans h2.symm)) (by decide)
    | exact absurd (K (wa 1) (wa 3) (h.trans h1.symm) (h.trans h3.symm)) (by decide)
    | exact absurd (K (wa 2) (wa 3) (h.trans h2.symm) (h.trans h3.symm)) (by decide)
    | exact absurd (K (wb 0) (wc 3) (h0.trans h1.symm) (h0.trans h3.symm)) (by decide)
    | exact absurd (K (wb 1) (wc 0) (h1.trans h2.symm) (h1.trans h0.symm)) (by decide)
    | exact absurd (K (wb 2) (wc 1) (h2.trans h3.symm) (h2.trans h1.symm)) (by decide)
    | exact absurd (K (wb 3) (wc 2) (h3.trans h0.symm) (h3.trans h2.symm)) (by decide)
