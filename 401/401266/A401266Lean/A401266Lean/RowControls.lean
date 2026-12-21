import A401266Lean.SevenEdgeRows

/-! Compare decisions on seventeen points and the actual sets of admissible rows on fifteen points. Both orders of the index search are allowed by numbering the input list in the chosen order. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowClique
open RowSearch

theorem compare_searches {r s : ℕ → Family} {A B : Points}
    (hv : V.card = 17) (need : (targets V H 8).Nonempty)
    (b c : Policy)
    (short : ∀ M, Emits b false (unused H V) (targets V H 8) 8 M ↔ ∃ i ∈ A, r i = M)
    (full : ∀ M, Every c (unused H V) (targets V H 8) 8 M ↔ ∃ j ∈ B, s j = M)
    (n : ℕ) : Select r A ∅ n ↔ Select s B ∅ n := by
  rw [partial_selection hv need b short]
  apply (selection need _).symm
  intro M
  have cap : V.card / 2 = 8 := by rw [hv]
  have all := every_capacity (V := V) (H := H) (k := 8) (M := M) c
  rw [cap] at all
  exact LeastMatching.visit_iff.trans (all.symm.trans (full M))

end RowClique

namespace LeastMatching
open RowSearch
variable {M : Family}

theorem required_sizes (p : Policy) :
    (Feasible (unused H V) (targets V H 8) M ∧ sizes H.card M.card) ↔
    (Emits p true (unused H V) (targets V H 8) 7 M ∨
      (H.card = 16 ∧ Emits p true (unused H V) (targets V H 8) 6 M)) := by
  rw [exact_iff,exact_iff]
  unfold sizes
  tauto

theorem high_group (hv : V.card = 15) (p : Policy) :
    (Emits p true (unused H V) (targets V H 8) 7 M ∧
      V \ M.biUnion id = {x}) ↔ FixedHole V H (targets V H 8) x M := by
  have hole {y : ℕ} (m : FixedHole V H (targets V H 8) y M) :
      V \ M.biUnion id = {y} := by
    obtain ⟨_,hy,eq⟩ := fixed_iff.mp m
    rw [eq]
    ext z
    simp only [mem_sdiff,mem_erase,mem_singleton]
    grind
  constructor
  · rintro ⟨out,miss⟩
    obtain ⟨y,f,_⟩ := (split_seven hv p).mp out
    have eq : y = x := singleton_inj.mp ((hole f).symm.trans miss)
    exact eq ▸ f
  · intro f
    refine ⟨(split_seven hv p).mpr ⟨x,f,?_⟩,hole f⟩
    exact fun _ t => singleton_inj.mp ((hole t).symm.trans (hole f))

end LeastMatching

end A401266Lean
