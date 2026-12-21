import A401266Lean.Pairs

/-! Extending the block family without creating new independent sets. -/

namespace A401266Lean
open Finset
open scoped Classical

variable {V T : Points} {H J : Family}

/-- All triangles of the graph with the given pairs as edges. -/
def triangles (V : Points) (G : Family) : Family :=
  (V.powersetCard 3).filter fun t => t.powersetCard 2 ⊆ G

theorem mem_triangles {G : Family} :
    T ∈ triangles V G ↔ T ⊆ V ∧ T.card = 3 ∧ T.powersetCard 2 ⊆ G := by
  simp only [triangles,mem_filter,mem_powersetCard,and_assoc]

def Saturated (V : Points) (H : Family) : Prop :=
  ∀ J : Family, System V J → H ⊆ J → J = H

theorem alpha_antitone (V : Points) (hh : H ⊆ J) : alpha V J ≤ alpha V H := by
  apply alpha_le.mpr
  intro s hs hf
  exact le_alpha hs fun t ht => hf t (hh ht)

theorem System.saturate (h : System V H) :
    ∃ J, System V J ∧ H ⊆ J ∧ Saturated V J ∧ alpha V J ≤ alpha V H := by
  let options := (V.powersetCard 3).powerset.filter (fun J => System V J ∧ H ⊆ J)
  have mem (K : Family) (hk : System V K) (hs : H ⊆ K) : K ∈ options :=
    mem_filter.mpr ⟨mem_powerset.mpr fun t ht =>
      mem_powersetCard.mpr ⟨hk.inside _ ht,hk.triple _ ht⟩,hk,hs⟩
  obtain ⟨J,hj,hm⟩ := exists_max_image options card ⟨H,mem H h (Subset.refl _)⟩
  obtain ⟨hj',hs⟩ := (mem_filter.mp hj).2
  refine ⟨J,hj',hs,?_,alpha_antitone V hs⟩
  intro K hk hsub
  exact (eq_of_subset_of_card_le hsub (hm K (mem K hk (hs.trans hsub)))).symm

theorem System.insert_unused (h : System V H) (ht : T ∈ triangles V (unused H V)) :
    System V (insert T H) ∧ T ∉ H := by
  obtain ⟨hs,h3,hp⟩ := mem_triangles.mp ht
  have sep : ∀ p : Points, p.card = 2 → p ⊆ T → ∀ t ∈ H, ¬ p ⊆ t :=
    fun p hc hi => (mem_filter.mp (hp (mem_powersetCard.mpr ⟨hi,hc⟩))).2
  constructor
  · constructor
    · intro t hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact hs
      · exact h.inside _ hmem
    · intro t hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact h3
      · exact h.triple _ hmem
    · apply linear_iff_unique_pair.mpr
      intro p hc t htIn u huIn hpt hpu
      rcases mem_insert.mp htIn with rfl | h1 <;> rcases mem_insert.mp huIn with rfl | h2
      · rfl
      · exact (sep p hc hpt _ h2 hpu).elim
      · exact (sep p hc hpu _ h1 hpt).elim
      · exact linear_iff_unique_pair.mp h.linear _ hc _ h1 _ h2 hpt hpu
  · obtain ⟨p,hi,hc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    exact fun hh => sep p hc hi T hh hi

theorem Saturated.no_triangle (hs : Saturated V H) (h : System V H) :
    triangles V (unused H V) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hi,hn⟩ := h.insert_unused ht
  exact hn (hs _ hi (subset_insert _ _) ▸ mem_insert_self _ _)

end A401266Lean
