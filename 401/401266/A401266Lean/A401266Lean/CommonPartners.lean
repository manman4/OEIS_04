import A401266Lean.CubicTriangle

/-! Counting pairs (edge, common block partner). An edge needs at least
two partners, and each edge in a triangle needs at least three. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

def common (S : Points) (B : Family) (e : Points) :=
  S.filter fun t => e ⊆ neighbors B S t

variable (h : CubicModel S D B)
include h

theorem neighbor_iff :
    w ∈ neighbors B S u ↔ w ≠ u ∧ ∃ T ∈ B, u ∈ T ∧ w ∈ T := by
  constructor
  · intro hm
    obtain ⟨p,hp,hw⟩ := mem_biUnion.mp hm
    obtain ⟨hs,_,ht⟩ := mem_row.mp hp
    exact ⟨(mem_erase.mp (hs hw)).1,_,ht,mem_insert_self _ _,mem_insert_of_mem hw⟩
  · rintro ⟨hn,T,ht,hu,hw⟩
    refine mem_biUnion.mpr ⟨T.erase u,mem_row.mpr ⟨erase_subset_erase _ (h.sys.inside _ ht),
      ?_,by rwa [insert_erase hu]⟩,mem_erase.mpr ⟨hn,hw⟩⟩
    rw [card_erase_of_mem hu,h.sys.triple _ ht]

theorem neighbor_symm (hm : w ∈ neighbors B S u) : u ∈ neighbors B S w := by
  obtain ⟨hn,T,ht,hu,hw⟩ := h.neighbor_iff.mp hm
  exact h.neighbor_iff.mpr ⟨hn.symm,T,ht,hw,hu⟩

theorem avoids_clique (hq : Q.powersetCard 2 ⊆ D) (hu : u ∈ Q) :
    neighbors B S u ⊆ S \ Q := by
  intro w hw
  obtain ⟨hn,T,ht,hu',hw'⟩ := h.neighbor_iff.mp hw
  refine mem_sdiff.mpr ⟨h.sys.inside _ ht hw',fun hm => free_pair (h.free _ ht) hw' hu' ?_⟩
  exact hq (mem_powersetCard.mpr ⟨insert_subset hm (singleton_subset_iff.mpr hu),
    card_eq_two.mpr ⟨_,_,hn,rfl⟩⟩)

theorem common_bound (hs : Q ⊆ S) (hq : Q.powersetCard 2 ⊆ D)
    (he : T ∈ Q.powersetCard 2) : Q.card ≤ (common S B T).card := by
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp he
  obtain ⟨u,v,hn,rfl⟩ := card_eq_two.mp hc
  have hu := sub (mem_insert_self _ _)
  have hv := sub (by simp : v ∈ ({u,v} : Points))
  have su := h.avoids_clique hq hu
  have sv := h.avoids_clique hq hv
  have hi : neighbors B S u ∩ neighbors B S v ⊆ common S B {u,v} := by
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨(mem_sdiff.mp (su hw)).1,insert_subset (h.neighbor_symm hw)
      (singleton_subset_iff.mpr (h.neighbor_symm hw'))⟩
  have eq := card_union_add_card_inter (neighbors B S u) (neighbors B S v)
  rw [h.sys.neighbor_card,h.sys.neighbor_card,h.regular_blocks (hs hu),
    h.regular_blocks (hs hv)] at eq
  have cap := card_le_card (union_subset su sv)
  rw [card_sdiff_of_subset hs,h.size] at cap
  have := card_le_card hi
  have := card_le_card hs
  rw [h.size] at this
  omega

theorem common_lower : 39 ≤ ∑ e ∈ D, (common S B e).card := by
  obtain ⟨Q,hQ⟩ := h.has_triangle
  obtain ⟨hs,h3,hq⟩ := mem_triangles.mp hQ
  have low : ∀ e ∈ D, 2 + (if e ∈ Q.powersetCard 2 then 1 else 0) ≤ (common S B e).card := by
    intro e he
    split
    · rename_i hm
      have := h.common_bound hs hq hm
      omega
    · obtain ⟨sub,hc⟩ := mem_powersetCard.mp (h.graph he)
      have hh : e.powersetCard 2 ⊆ D := by
        intro p hp
        obtain ⟨hs',hp'⟩ := mem_powersetCard.mp hp
        rwa [eq_of_subset_of_card_le hs' (by omega)]
      have := h.common_bound sub hh (mem_powersetCard.mpr ⟨Subset.rfl,hc⟩)
      omega
  have hn := sum_le_sum low
  have eq : D.filter (fun e => e ∈ Q.powersetCard 2) = Q.powersetCard 2 := by
    ext e; rw [mem_filter]; exact and_iff_right_of_imp (fun he => hq he)
  rw [sum_add_distrib,sum_const_nat (m:=2) (fun _ _ => rfl),h.edges,← sum_filter,
    ← card_eq_sum_ones,eq,card_powersetCard,h3,show Nat.choose 3 2 = 3 by decide] at hn
  exact hn

end A401266Lean.CubicModel
