import A404254Lean.PartLimit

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

theorem partOccupied (mi : i ∈ C) : ∃ x ∈ colored G C R, x ∈ partAt G C R i := by
  by_contra! e
  have sub : colored G C R ⊆ (C.erase i).biUnion (partAt G C R) := by
    intro l ml
    obtain ⟨r,mr,pr⟩ := mem_biUnion.mp (h.palette n ml)
    have d : r ≠ i := fun eq => e l ml (eq ▸ pr)
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨d,mr⟩,pr⟩
  have bd : ∀ r ∈ C.erase i, (partAt G C R r).card ≤ 2 := by
    intro r mr
    have k' := h.partLimit n (mem_erase.mp mr).2
    rw [h.fullThree n] at k'
    exact k'
  have b' := (h.manyColored n).trans ((card_le_card sub).trans (familyLimit _ _ _ bd))
  rw [card_erase_of_mem mi,n] at b'
  omega

theorem allPartEdges (mi : i ∈ C) :
    (partAt G C R i).card = 2 ∧ G.clique (partAt G C R i) := by
  obtain ⟨j',m⟩ := card_pos.mp (show 0 < (C.erase i).card by
    rw [card_erase_of_mem mi,n]; decide)
  obtain ⟨d,mj⟩ := mem_erase.mp m
  obtain ⟨x',c,p'⟩ := h.partOccupied n mj
  obtain ⟨r,_,sz,e⟩ := h.coloredInfo n c
  have link : i ∈ G.nbr C x' := by
    rw [(mem_filter.mp p').2]
    exact mem_erase.mpr ⟨d.symm,mi⟩
  have a' := (h.remSizes n r sz link).2.2 e
  have b' := (h.innerGroup n r sz link).1
  have k' := h.partLimit n mi
  rw [h.fullThree n] at k'
  have eq := eq_of_subset_of_card_le
    (show remPart G C R x' ∩ partAt G C R i ⊆ partAt G C R i from inter_subset_right)
    (by rw [a']; exact k')
  rw [eq] at a' b'
  exact ⟨a',b'⟩

theorem shareFull (mx : x ∈ colored G C R) (my : y ∈ colored G C R) :
    ∃ z ∈ fullPart G C R, G.adj x z ∧ G.adj y z := by
  have r := h.coloredInfo n mx
  have s' := h.coloredInfo n my
  have aux {l w' : ℕ} (ml : l ∈ colored G C R) (mw : w' ∈ fullPart G C R)
      (e : ¬G.adj l w') : w' ∈ G.miss R l ∩ fullPart G C R := by
    have d : w' ≠ l := fun eq =>
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp ml).1).1).2 (eq ▸ mw)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp mw).1,d,e⟩,mw⟩
  by_contra! o
  have sub : fullPart G C R ⊆ (G.miss R x ∩ fullPart G C R) ∪
      (G.miss R y ∩ fullPart G C R) := by
    intro l ml
    by_cases e : G.adj x l
    · exact mem_union_right _ (aux my ml (o l ml e))
    · exact mem_union_left _ (aux mx ml e)
  have b' := (card_le_card sub).trans (card_union_le ..)
  have k' : (fullPart G C R).card ≤ losses G C R x + losses G C R y := b'
  rw [h.fullThree n,r.2.1,s'.2.1] at k'
  omega

end FarPair

end A404254Lean.Graph
