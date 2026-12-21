import A401266Lean.IntersectionGraph

/-! Lifting a matching to a cover. One point covers each matched pair
of blocks. Any other blocks can be covered individually. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def Covers (H : Family) (C : Points) : Prop := ∀ t ∈ H, ∃ y ∈ t, y ∈ C

namespace System
variable (h : System V H)
include h

theorem cover_lower {C : Points} (hc : Covers H C) : V.card ≤ alpha V H + C.card := by
  have hf := le_alpha (sdiff_subset : V \ C ⊆ V) ((h.cover_iff C).mp hc)
  have := le_card_sdiff C V
  omega

theorem choose_cover : ∃ C : Points, C.card ≤ H.card ∧ Covers H C := by
  classical
  let f := fun t : Points => if ht : t.Nonempty then t.min' ht else 0
  refine ⟨H.image f,card_image_le,?_⟩
  intro t ht
  have hp := card_pos.mp (show 0 < t.card by rw [h.triple _ ht]; decide)
  refine ⟨f t,?_,mem_image_of_mem _ ht⟩
  simp only [f,dif_pos hp]
  exact min'_mem _ _

theorem count_cover : V.card ≤ alpha V H + H.card := by
  obtain ⟨C,hc,hh⟩ := h.choose_cover
  exact (h.cover_lower hh).trans (Nat.add_le_add_left hc _)

theorem matching_points {M : Finset Family} (hm : M ⊆ intersectionGraph V H) :
    ∃ C : Points, C.card = M.card ∧ Covers (M.biUnion id) C := by
  let C := (doubles V H).filter (fun x => Matching.star H x ∈ M)
  have eq : C.image (Matching.star H) = M := by
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hx).2
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hm hp)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩,rfl⟩
  have inj : Set.InjOn (Matching.star H) C :=
    fun _ ha _ hb => h.doubles_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
  refine ⟨C,by rw [← card_image_of_injOn inj,eq],?_⟩
  intro t ht
  obtain ⟨p,hp,ht⟩ := mem_biUnion.mp ht
  rw [← eq] at hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact ⟨x,(mem_filter.mp ht).2,hx⟩

theorem perfect_cover (hp : Matching.Perfect H (intersectionGraph V H)) :
    ∃ C : Points, C.card * 2 = H.card ∧ Covers H C := by
  obtain ⟨M,hm,hd,he⟩ := hp
  obtain ⟨C,hc,hf⟩ := h.matching_points hm
  rw [he] at hf
  exact ⟨C,by rw [hc]; exact Matching.size graph_sub hm hd he,hf⟩

theorem graph_lower (hd : ∀ x ∈ V, degree H x ≤ 2) :
    H.card * 3 ≤ V.card + (intersectionGraph V H).card := by
  have bound : ∀ x ∈ V, degree H x ≤ 1 + if degree H x = 2 then 1 else 0 := by
    intro x hx
    have := hd x hx
    split <;> omega
  have le := sum_le_sum bound
  rw [h.degree_sum,sum_add_distrib,← card_eq_sum_ones,← sum_filter,← card_eq_sum_ones] at le
  rw [h.intersection_count]
  exact le

theorem cap_if_small (hx : x ∈ V) : V.card + degree H x ≤ alpha V H + H.card + 1 := by
  have he := (h.restrictTo (V.erase x)).count_cover
  rw [card_erase_of_mem hx] at he
  have := alpha_restrict_le (H:=H) (erase_subset x V)
  have := h.erase_count x
  omega

end System

end A401266Lean
