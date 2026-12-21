import A401266Lean.CommonPartners

/-! Pairs of blocks meeting at a given point. Each unordered pair
occurs only once, and the union of its two blocks contains just one graph edge. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

def meetings (B : Family) (x : ℕ) := (B.filter (fun t => x ∈ t)).powersetCard 2

def insideEdges (D : Family) (P : Family) := D.filter (fun e => e ⊆ P.biUnion id)

variable (h : CubicModel S D B)
include h

theorem meetings_count (hu : u ∈ S) : (meetings B u).card = 3 := by
  unfold meetings
  rw [card_powersetCard]
  change (degree B u).choose 2 = 3
  rw [h.regular_blocks hu]; decide

theorem meeting_total : (S.biUnion (meetings B)).card = 36 := by
  have dis : (S : Set ℕ).PairwiseDisjoint (meetings B) := by
    intro u _ v _ hn
    apply disjoint_left.mpr
    intro P hu hv
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have hs' := (mem_powersetCard.mp hv).1
    obtain ⟨T,U,ne,rfl⟩ := card_eq_two.mp hc
    have ht : T ∈ ({T,U} : Family) := by simp
    have hU : U ∈ ({T,U} : Family) := by simp
    have line := h.sys.linear T (mem_filter.mp (hs ht)).1 U (mem_filter.mp (hs hU)).1 ne
    exact hn (card_le_one.mp line _ (mem_inter.mpr
      ⟨(mem_filter.mp (hs ht)).2,(mem_filter.mp (hs hU)).2⟩) _
      (mem_inter.mpr ⟨(mem_filter.mp (hs' ht)).2,(mem_filter.mp (hs' hU)).2⟩))
  rw [card_biUnion dis,sum_const_nat (fun _ hy => h.meetings_count hy),h.size]

theorem orient (ht : T ∈ B) (hu : U ∈ B) (he : ({u,v} : Points) ∈ D)
    (ha : u ∈ T ∪ U) (hb : v ∈ T ∪ U) :
    (u ∈ T \ U ∧ v ∈ U \ T) ∨ (v ∈ T \ U ∧ u ∈ U \ T) := by
  have nt : u ∈ T → v ∉ T := fun a b => free_pair (h.free _ ht) a b he
  have nu : u ∈ U → v ∉ U := fun a b => free_pair (h.free _ hu) a b he
  simp only [mem_union,mem_sdiff] at ha hb ⊢
  tauto

theorem unique_edge {P : Family} (hp : P ∈ meetings B u) : (insideEdges D P).card = 1 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨T,U,hn,rfl⟩ := card_eq_two.mp hc
  obtain ⟨ht,ut⟩ := mem_filter.mp (hs (mem_insert_self _ _))
  obtain ⟨hu,uu⟩ := mem_filter.mp (hs (by simp : U ∈ ({T,U} : Family)))
  have ha : T ∈ active S D B := by rwa [h.all_active]
  obtain ⟨a,at',b,bu,he,uniq⟩ := (h.touching ha hu hn.symm ut uu).2
  have eq : ({T,U} : Family).biUnion id = T ∪ U := by simp
  apply card_eq_one.mpr
  refine ⟨{a,b},?_⟩
  ext e
  rw [insideEdges,mem_filter,eq,mem_singleton]
  constructor
  · rintro ⟨hed,sub⟩
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (h.graph hed)).2
    rcases h.orient ht hu hed (sub (by simp)) (sub (by simp)) with ⟨hi,hj⟩|⟨hj,hi⟩
    · obtain ⟨rfl,rfl⟩ := uniq _ hi _ hj hed
      rfl
    · have flip : ({j,i} : Points) = {i,j} := by ext; simp [or_comm]
      obtain ⟨rfl,rfl⟩ := uniq _ hj _ hi (by rwa [flip])
      exact flip.symm
  · rintro rfl
    exact ⟨he,insert_subset (mem_union_left _ (mem_sdiff.mp at').1)
      (singleton_subset_iff.mpr (mem_union_right _ (mem_sdiff.mp bu).1))⟩

end A401266Lean.CubicModel
