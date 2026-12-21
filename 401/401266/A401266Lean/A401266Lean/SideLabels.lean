import A401266Lean.SideExchange

/-! An internally unused pair on the eleven-point side is either the opposite edge of the unused square or has a unique label in the ten-point side. The same dichotomy works after restriction to the outer points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s

theorem across (hz : x ∈ V \ X) (p : Points) (hp : p ∈ row H X x) : x ∈ Y := by
  have o : Oriented V H a b c d X Y := Or.inl s
  obtain ⟨sub,sz,t⟩ := mem_row.mp hp
  have m : p ∈ row H (V \ {a,b}) x := mem_row.mpr ⟨sub.trans s.left_sub,sz,t⟩
  have n : x ∉ ({a,b} : Points) := by
    intro z
    simp only [mem_insert,mem_singleton] at z
    rcases z with rfl|rfl
    · exact s.ax _ m sub
    · exact s.bx _ m sub
  have hm : x ∈ X ∪ Y := by rw [o.parts]; exact mem_sdiff.mpr ⟨sdiff_subset hz,n⟩
  exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hz).2

include h hv
theorem side_label (sw : W ⊆ X) (hp : U ∈ unused (restrict H X) W) :
    U ≠ ({c,d} : Points) ↔ ∃! z, z ∈ Y ∧ U ∈ row H W z := by
  obtain ⟨p,free⟩ := mem_filter.mp hp
  obtain ⟨sub,num⟩ := mem_powersetCard.mp p
  constructor
  · intro ne
    have ux : U ∈ unused (restrict H X) X :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans sw,num⟩,free⟩
    obtain ⟨z,hz,m⟩ := h.outside_label ux (mt (s.only_gap h hv) ne)
    have mz := s.across hz _ m
    have ze : U ∈ row H W z := mem_row.mpr ⟨sub,num,(mem_row.mp m).2.2⟩
    refine ⟨z,⟨mz,ze⟩,?_⟩
    rintro y ⟨_,my⟩
    by_contra ny
    exact disjoint_left.mp (h.rows_disjoint (fun q => (mem_sdiff.mp hz).2 (sw q)) (Ne.symm ny)) ze my
  · rintro ⟨z,⟨_,m⟩,_⟩ rfl
    exact (mem_filter.mp s.opposite).2 _ (mem_row.mp m).2.2 (subset_insert _ _)

end Sides

end A401266Lean
