import A401266Lean.MeetingPairs

/-! The common partners would account for at least 39 meetings but
there are only 36. This rules out independence number six in order sixteen. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

variable (h : CubicModel S D B)
include h

theorem encoded (u : ℕ) :
    D.filter (fun e => e ⊆ neighbors B S u) ⊆
      (meetings B u).biUnion (insideEdges D) := by
  intro e he
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (h.graph he)).2
  obtain ⟨_,T,ht,ut,at'⟩ := h.neighbor_iff.mp (hs (mem_insert_self _ _))
  obtain ⟨_,U,hU,uu,bu⟩ := h.neighbor_iff.mp (hs (by simp : b ∈ ({a,b} : Points)))
  have ne : T ≠ U := by
    rintro rfl
    exact free_pair (h.free _ ht) at' bu he
  have hp : ({T,U} : Family) ∈ meetings B u := mem_powersetCard.mpr
    ⟨insert_subset (mem_filter.mpr ⟨ht,ut⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨hU,uu⟩)),card_eq_two.mpr ⟨_,_,ne,rfl⟩⟩
  refine mem_biUnion.mpr ⟨_,hp,mem_filter.mpr ⟨he,?_⟩⟩
  rw [show ({T,U} : Family).biUnion id = T ∪ U by simp]
  exact insert_subset (mem_union_left _ at') (singleton_subset_iff.mpr (mem_union_right _ bu))

theorem common_upper : (∑ e ∈ D, (common S B e).card) ≤ 36 := by
  have hd (t : ℕ) (ht : t ∈ S) : (D.filter (fun e => e ⊆ neighbors B S t)).card ≤ 3 := by
    have le := (card_le_card (h.encoded t)).trans card_biUnion_le
    rw [sum_const_nat (fun _ hp => h.unique_edge hp),h.meetings_count ht] at le
    exact le
  unfold common
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp only [← sum_filter,← card_eq_sum_ones]
  have le := sum_le_sum hd
  rw [sum_const_nat (m:=3) (fun _ _ => rfl),h.size] at le
  exact le

theorem impossible : False := by
  have := h.common_lower.trans h.common_upper
  omega

end A401266Lean.CubicModel
