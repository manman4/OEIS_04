import A401266Lean.FullLink

/-! Under the two explicit inputs a 23-point counterexample must have 83 blocks.
The four unused pairs are supported on precisely four points of degree ten. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def deficient23 (V : Points) (H : Family) := V \ fullPoints V H

namespace System
variable (h : System V H) (hv : V.card = 23)
include h hv

theorem blocks83 (ha : alpha V H ≤ 8) (hb : Min17 V H) : H.card = 83 := by
  obtain ⟨lo,hi⟩ := h.range23 hv (fun S hs he => (hb S hs he).1)
  rcases (show H.card = 79 ∨ H.card = 80 ∨ H.card = 81 ∨ H.card = 82 ∨ H.card = 83
    by omega) with he|he|he|he|he
  · exact (h.not79 hv ha hb he).elim
  · exact (h.not80 hv ha hb he).elim
  · exact (h.not81 hv ha hb he).elim
  · exact (h.not82 hv ha hb he).elim
  · exact he

theorem four_holes (hc : H.card = 83) : (unused H V).card = 4 := by
  have := h.pair_count
  rw [hv,hc,show Nat.choose 23 2 = 253 by decide] at this
  omega

theorem hole_support (hx : x ∈ V) :
    missingPartners V H x ⊆ (deficient23 V H).erase x := by
  intro y hy
  obtain ⟨hne,hyv⟩ := mem_erase.mp (mem_sdiff.mp hy).1
  refine mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hyv,?_⟩⟩
  intro hf
  obtain ⟨t,ht,hty,htx⟩ := h.full_used hv hf hx hne.symm
  exact (mem_sdiff.mp hy).2 ((h.neighbor_iff hne).mpr ⟨t,ht,htx,hty⟩)

theorem holes_in_low : unused H V ⊆ (deficient23 V H).powersetCard 2 := by
  intro p hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
  refine mem_powersetCard.mpr ⟨?_,hc⟩
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hc
  have ha := hs (mem_insert_self _ _)
  have hb := hs (by simp : b ∈ ({a,b} : Points))
  have hy := h.hole_support hv ha ((h.unused_iff ha).mpr hp)
  rw [pair_comm] at hp
  have hx := h.hole_support hv hb ((h.unused_iff hb).mpr hp)
  exact insert_subset (mem_erase.mp hx).2 (singleton_subset_iff.mpr (mem_erase.mp hy).2)

theorem four_low (hc : H.card = 83) : (deficient23 V H).card = 4 := by
  have he := card_le_card (h.holes_in_low hv)
  rw [h.four_holes hv hc,card_powersetCard] at he
  have hs : fullPoints V H ⊆ V := filter_subset _ _
  have ub := h.full_count hv
  have hl : (deficient23 V H).card ≤ 4 := by
    rw [deficient23,card_sdiff_of_subset hs,hv]
    omega
  by_contra ne
  have four := show (deficient23 V H).card = 0 ∨ (deficient23 V H).card = 1 ∨
      (deficient23 V H).card = 2 ∨ (deficient23 V H).card = 3 by omega
  rcases four with hx|hx|hx|hx <;> rw [hx] at he <;> contradiction

theorem low_degree (hc : H.card = 83) (hx : x ∈ deficient23 V H) :
    degree H x = 10 ∧ (missingPartners V H x).card = 2 := by
  obtain ⟨hxv,hn⟩ := mem_sdiff.mp hx
  have ne : degree H x ≠ 11 := fun e => hn (mem_filter.mpr ⟨hxv,e⟩)
  have cap := card_le_card (h.hole_support hv hxv)
  rw [card_erase_of_mem hx,h.four_low hv hc] at cap
  have sz := h.unused_degree hxv
  have ub := h.degree_bound hxv
  unfold missingPartners at cap ⊢
  omega

end System

end A401266Lean
