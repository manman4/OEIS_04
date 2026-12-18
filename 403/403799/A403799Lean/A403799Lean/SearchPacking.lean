import A403799Lean.Lift

/-! A search instance consists of parallel classes and additional
edge-disjoint triples. Its definition is independent of a colouring. -/
namespace A403799
open Finset
open scoped Classical
abbrev Bundle := Finset (Blocks 15)

structure ParallelFamily (F : Bundle) : Prop where
  size : 3 ≤ F.card ∧ F.card ≤ 7
  parts : ∀ A ∈ F, A.card = 5 ∧ A.biUnion id = univ ∧ ∀ s ∈ A, s.card = 3
  separate : Set.Pairwise (↑F : Set (Blocks 15)) (fun A B => ∀ s ∈ A, ∀ t ∈ B, Compatible s t)

def allBlocks (F : Bundle) (X : Blocks 15) := F.biUnion id ∪ X
def unusedEdges (T : Blocks 15) := edges (univ : Finset Point) \ T.biUnion edges

structure Packing (F : Bundle) (X : Blocks 15) : Prop where
  family : ParallelFamily F
  extras : ∀ s ∈ X, s.card = 3 ∧ ∀ t ∈ F.biUnion id, Compatible s t
  pairs : Set.Pairwise (↑X : Set Face) Compatible
  range : 30 ≤ (allBlocks F X).card ∧ (allBlocks F X).card ≤ 35
  count : X.card + 5*F.card = (allBlocks F X).card

variable {f : Paint} {m : Mark}

theorem parallel_projection (hf : Valid f) : ParallelFamily (classes f) := by
  constructor
  · rw [class_count hf]; exact (case_bounds f hf).2.2
  · intro A h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have a := parallel_cover f hf hi
    refine ⟨?_,?_,?_⟩
    · rw [packed,card_image_iff.mpr, a.1]
      intro p hp q hq e
      exact support_inj f (by decide) hf (arm_mem f hp).1 (arm_mem f hq).1 e
    · rw [packed,image_biUnion]; exact a.2
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      exact (triple_in (arm_mem f hp).1).2
  · intro A ha B hb ne s hs t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show A ∈ classes f from ha)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show B ∈ classes f from hb)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    apply triangles_linear (by decide) hf (triple_in (arm_mem f hp).1) (triple_in (arm_mem f hq).1)
    intro e
    subst q
    exact ne (congrArg (fun k => packed (armSet f k)) (arm_unique f hp hq))

lemma fixed_blocks (f : Paint) : (classes f).biUnion id = packed (fixed f) := by
  rw [classes,image_biUnion]
  ext s
  simp only [id_eq,packed,fixed,mem_biUnion,mem_image]
  constructor
  · rintro ⟨i,hi,p,hp,rfl⟩; exact ⟨p,⟨i,hi,hp⟩,rfl⟩
  · rintro ⟨p,⟨i,hi,hp⟩,rfl⟩; exact ⟨i,hi,p,hp,rfl⟩

lemma packed_all (f : Paint) :
    allBlocks (classes f) (packed (extras f)) = packed (allCherries f) := by
  have sub : fixed f ⊆ allCherries f := by
    intro p hp
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hp
    exact (arm_mem f a).1
  rw [allBlocks,fixed_blocks,packed,packed,← image_union,extras,union_sdiff_of_subset sub]
  rfl

lemma unused_projection (f : Paint) :
    unusedEdges (packed (allCherries f)) = outside f := by
  rw [unusedEdges,packed,image_biUnion]
  rfl

lemma pack_card (hf : Valid f) : (packed (allCherries f)).card = (allCherries f).card :=
  card_image_iff.mpr (support_inj f (by decide) hf)

theorem packing_projection (hf : Valid f) (h : Candidate15 f m) :
    Packing (classes f) (packed (extras f)) := by
  refine ⟨parallel_projection hf,?_,h.compatible,?_,?_⟩
  · rw [fixed_blocks]; exact h.eligible
  · rw [packed_all,pack_card hf]; exact h.rangeB
  · rw [packed_all,pack_card hf,class_count hf]; exact h.count

end A403799
