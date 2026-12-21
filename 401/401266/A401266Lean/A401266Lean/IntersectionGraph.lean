import A401266Lean.MatchingCubic
import A401266Lean.Pairs

/-! The intersection graph for systems of maximum point degree two.
Vertices are blocks. A double point names the edge between its two blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def doubles (V : Points) (H : Family) := V.filter (fun x => degree H x = 2)

def intersectionGraph (V : Points) (H : Family) :=
  (doubles V H).image (Matching.star H)

theorem graph_sub : intersectionGraph V H ⊆ H.powersetCard 2 := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp hx).2⟩

namespace System
variable (h : System V H)
include h

theorem doubles_inj : Set.InjOn (Matching.star H) (doubles V H) := by
  intro x hx y _ he
  have h2 : (Matching.star H x).card = 2 := (mem_filter.mp hx).2
  obtain ⟨t,u,ne,eq⟩ := card_eq_two.mp h2
  have ht : t ∈ Matching.star H x := by rw [eq]; simp
  have hu : u ∈ Matching.star H x := by rw [eq]; simp
  have ht' : t ∈ Matching.star H y := he ▸ ht
  have hu' : u ∈ Matching.star H y := he ▸ hu
  exact card_le_one.mp (h.linear _ (mem_filter.mp ht).1 _ (mem_filter.mp hu).1 ne) _
    (mem_inter.mpr ⟨(mem_filter.mp ht).2,(mem_filter.mp hu).2⟩) _
    (mem_inter.mpr ⟨(mem_filter.mp ht').2,(mem_filter.mp hu').2⟩)

theorem intersection_count : (intersectionGraph V H).card = (doubles V H).card :=
  card_image_of_injOn h.doubles_inj

theorem intersection_iff (hd : ∀ x ∈ V, degree H x ≤ 2)
    (ht : T ∈ H) (hu : U ∈ H) (hn : T ≠ U) :
    ({T,U} : Family) ∈ intersectionGraph V H ↔ (T ∩ U).Nonempty := by
  constructor
  · intro hp
    obtain ⟨x,_,he⟩ := mem_image.mp hp
    exact ⟨x,mem_inter.mpr ⟨(mem_filter.mp (show T ∈ Matching.star H x by rw [he]; simp)).2,
      (mem_filter.mp (show U ∈ Matching.star H x by rw [he]; simp)).2⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hxt,hxu⟩ := mem_inter.mp hx
    have hv := h.inside _ ht hxt
    have hs : ({T,U} : Family) ⊆ Matching.star H x :=
      insert_subset (mem_filter.mpr ⟨ht,hxt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,hxu⟩))
    have hc : ({T,U} : Family).card = 2 := card_eq_two.mpr ⟨_,_,hn,rfl⟩
    have eq := eq_of_subset_of_card_le hs (by rw [hc]; exact hd _ hv)
    have deg : degree H x = 2 := (congrArg card eq.symm).trans hc
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hv,deg⟩,eq.symm⟩

theorem intersection_degree (ht : T ∈ H) :
    Matching.deg (intersectionGraph V H) T = (T ∩ doubles V H).card := by
  have he : Matching.star (intersectionGraph V H) T =
      (T ∩ doubles V H).image (Matching.star H) := by
    ext p
    rw [Matching.star,mem_filter]
    constructor
    · rintro ⟨hp,hm⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp hm).2,hx⟩,rfl⟩
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨hm,hx⟩ := mem_inter.mp hx
      exact ⟨mem_image_of_mem _ hx,mem_filter.mpr ⟨ht,hm⟩⟩
  rw [Matching.deg,he]
  exact card_image_of_injOn (fun _ ha _ hb => h.doubles_inj (mem_inter.mp ha).2 (mem_inter.mp hb).2)

theorem intersection_cap (ht : T ∈ H) : Matching.deg (intersectionGraph V H) T ≤ 3 := by
  rw [h.intersection_degree ht]
  exact (card_le_card inter_subset_left).trans (h.triple _ ht).le

end System

end A401266Lean
