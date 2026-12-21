import A401266Lean.FifteenBalance
import A401266Lean.CrossLabels

/-! The leave of any eight-point system with eight triples is a perfect matching.
A label is precisely the third point of a triple through an unused pair
of the restriction. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem regular_eight (hv : V.card = 8) (hc : H.card = 8) :
    ∀ x ∈ V, degree H x = 3 := by
  apply h.regular_when_full
  · intro x hx
    have := h.degree_bound hx
    omega
  · rw [hv,hc]

theorem eight_matching (hv : V.card = 8) (hc : H.card = 8) :
    PairsOn V (unused H V) ∧ (unused H V).biUnion id = V := by
  have unique (x : ℕ) (hx : x ∈ V) :
      ∃ y, ∀ z, ({x,z} : Points) ∈ unused H V ↔ z = y := by
    have hh := h.unused_degree hx
    rw [hv,h.regular_eight hv hc _ hx] at hh
    obtain ⟨y,hy⟩ := card_eq_one.mp hh
    exact ⟨y,fun z => by rw [← h.unused_iff hx,hy,mem_singleton]⟩
  have info (p) (hp : p ∈ unused H V) := mem_powersetCard.mp (mem_filter.mp hp).1
  have one (p : Points) (hp : p ∈ unused H V) (x y : ℕ)
      (hy : ∀ z, ({x,z} : Points) ∈ unused H V ↔ z = y) (hx : x ∈ p) :
      p = {x,y} := by
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (info p hp).2
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · rw [(hy b).mp hp]
    · rw [pair_comm] at hp ⊢
      rw [(hy a).mp hp]
  have pairs : PairsOn V (unused H V) := by
    refine ⟨fun _ hp => (info _ hp).1,fun _ hp => (info _ hp).2,?_⟩
    intro p hp q hq hn
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy⟩ := unique x ((info p hp).1 hx)
    exact hn ((one p hp x y hy hx).trans (one q hq x y hy hx').symm)
  refine ⟨pairs,Subset.antisymm pairs.union_sub ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := unique x hx
  exact mem_biUnion.mpr ⟨{x,y},(hy y).mpr rfl,mem_insert_self _ _⟩

theorem outside_label (hp : U ∈ unused (restrict H T) T)
    (used : U ∉ unused H T) :
    ∃ z ∈ V \ T, U ∈ row H T z := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hp
  have he : ¬ (∀ e ∈ H, ¬ U ⊆ e) := fun he => used (mem_filter.mpr ⟨hi,he⟩)
  push Not at he
  obtain ⟨e,he,sub⟩ := he
  have ne : ¬e ⊆ T := fun ht => hn e (mem_restrict.mpr ⟨he,ht⟩) sub
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr ne
  obtain ⟨hz,nz⟩ := mem_sdiff.mp hz
  obtain ⟨su,hu⟩ := mem_powersetCard.mp hi
  have eq := eq_of_subset_of_card_le (insert_subset hz sub)
    (by rw [card_insert_of_notMem (fun hm => nz (su hm)),hu,h.triple _ he])
  exact ⟨z,mem_sdiff.mpr ⟨h.inside _ he hz,nz⟩,mem_row.mpr ⟨su,hu,by rwa [eq]⟩⟩

end System

end A401266Lean
