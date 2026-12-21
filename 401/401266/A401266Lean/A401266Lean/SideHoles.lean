import A401266Lean.OrientedSides

/-! Inside either side, the global degree plus the number of internal missing partners is eleven. At an endpoint of the opposite edge each summand changes by one. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o

theorem low_iff (hx : x ∈ A) : x ∈ deficient23 V H ↔ x ∈ ({c,d} : Points) := by
  rw [← o.frame.rest,mem_sdiff]
  exact ⟨fun e => ⟨e,(mem_sdiff.mp (o.sub hx)).2⟩,And.left⟩

theorem low_inside (hx : x ∈ A) (hl : x ∈ deficient23 V H) :
    A ∩ deficient23 V H = {c,d} := by
  rcases o with s|s
  · exact s.inside_low
  · exact ((mem_sdiff.mp hl).2 (s.right_full hx)).elim

include h hv hc

theorem degree_correction (hx : x ∈ A) :
    degree H x + (A.erase x \ neighbors H V x).card = 11 := by
  by_cases hl : x ∈ deficient23 V H
  · have eq := o.low_inside hx hl
    have cp := (mem_powersetCard.mp (mem_filter.mp o.frame.opposite).1).2
    have xm : x ∈ ({c,d} : Points) := (o.low_iff hx).mp hl
    have same : A.erase x \ neighbors H V x = ({c,d} : Points).erase x := by
      apply Subset.antisymm
      · intro y hy
        have hy' : y ∈ missingPartners V H x :=
          sdiff_subset_sdiff (erase_subset_erase _ o.inside) (Subset.refl _) hy
        obtain ⟨yn,yq⟩ := mem_erase.mp (h.hole_support hv (o.inside hx) hy')
        rw [← eq]
        exact mem_erase.mpr ⟨yn,mem_inter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2,yq⟩⟩
      · intro y hy
        obtain ⟨yn,ym⟩ := mem_erase.mp hy
        have ya := (mem_inter.mp (eq.symm ▸ ym : y ∈ A ∩ deficient23 V H)).1
        have e : ({x,y} : Points) = {c,d} := eq_of_subset_of_card_le
          (insert_subset xm (singleton_subset_iff.mpr ym)) (by rw [cp,card_eq_two.mpr ⟨_,_,yn.symm,rfl⟩])
        have miss := (h.unused_iff (o.inside hx)).mpr (e.symm ▸ o.frame.opposite : ({x,y} : Points) ∈ unused H V)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨yn,ya⟩,(mem_sdiff.mp miss).2⟩
    rw [(h.low_degree hv hc hl).1,same,card_erase_of_mem xm,cp]
  · have hf : x ∈ fullPoints V H := by by_contra hn; exact hl (mem_sdiff.mpr ⟨o.inside hx,hn⟩)
    have z := h.unused_degree (o.inside hx)
    rw [hv,(mem_filter.mp hf).2] at z
    have le : (A.erase x \ neighbors H V x).card ≤ (V.erase x \ neighbors H V x).card :=
      card_le_card (sdiff_subset_sdiff (erase_subset_erase _ o.inside) (Subset.refl _))
    rw [(mem_filter.mp hf).2]
    omega

theorem base_row (hx : x ∈ A) :
    (row H (base a b C) x).card = 12 - A.card + degree (restrict H A) x := by
  rw [o.base_eq]
  have := h.row_balance o.inside hx
  have := o.degree_correction h hv hc hx
  have := o.sizes
  omega

end Oriented

end A401266Lean
