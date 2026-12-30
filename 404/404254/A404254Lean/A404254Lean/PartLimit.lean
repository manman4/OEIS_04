import A404254Lean.BucketLimit

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem partLimit (mi : i ∈ C) :
    (partAt G C R i).card ≤ 5 - (fullPart G C R).card := by
  have b' : (insert i (fullPart G C R ∪ partAt G C R i)).card ≤ 6 := by
    by_contra! e
    obtain ⟨T',m,c⟩ := exists_subset_card_eq (show 7 ≤ _ from e)
    have sub : insert i (fullPart G C R ∪ partAt G C R i) ⊆ V :=
      insert_subset (h.cmem mi).1 (union_subset (Subset.trans (filter_subset ..) h.restSubset)
        (Subset.trans (filter_subset ..) h.restSubset))
    exact free_three_iff.mp (h.groupFree n mi) (tri_mono m (h.hit _ (Subset.trans m sub) c))
  have dis : Disjoint (fullPart G C R) (partAt G C R i) := by
    apply disjoint_left.mpr
    intro l ml r
    have d := (partInfo n mi r).2.1
    have e := (mem_filter.mp ml).2
    omega
  have o : i ∉ fullPart G C R ∪ partAt G C R i := by
    intro m
    have r : i ∈ R := (mem_union.mp m).elim (fun l => (mem_filter.mp l).1)
      (fun l => (mem_filter.mp l).1)
    exact (h.rmem r).2.2.2 mi
  rw [card_insert_of_notMem o,card_union_of_disjoint dis] at b'
  omega

omit h n in
theorem coloredSize (G : Graph) (C R : Vertices) :
    (colored G C R).card = (onceSet G C R).card - (zeroSet G C R).card :=
  card_sdiff_of_subset (filter_subset ..)

theorem palette : colored G C R ⊆ C.biUnion (partAt G C R) := by
  intro l ml
  obtain ⟨r,_,d,_⟩ := h.coloredInfo n ml
  exact mem_biUnion.mpr (partAtType n r d)

theorem fullThree : (fullPart G C R).card = 3 := by
  have sz := h.fullSize n
  have t' := h.onceFloor n
  have k' := h.costLimit n
  have d := (card_le_card (h.palette n)).trans (familyLimit _ _ _ (fun _ m => h.partLimit n m))
  rw [n,coloredSize] at d
  by_contra e
  have r : (fullPart G C R).card = 0 ∨ (fullPart G C R).card = 1 ∨
      (fullPart G C R).card = 2 := by omega
  rcases r with b'|b'|b' <;> rw [b'] at t' <;> simp [Nat.choose] at t' <;> omega

theorem manyColored : 5 ≤ (colored G C R).card := by
  have t' := h.onceFloor n
  rw [h.fullThree n] at t'
  have k' := h.costLimit n
  rw [coloredSize]
  simp [Nat.choose] at t'
  omega

end FarPair

end A404254Lean.Graph
