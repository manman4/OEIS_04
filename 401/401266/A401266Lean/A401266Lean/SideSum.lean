import A401266Lean.SideComplements

/-! Complement counting on the two sides gives the same total as counting pairs in the 63 triples avoiding the two roots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {X Y W : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s h hv hc

theorem root_count : (restrict H (V \ {a,b})).card = 63 := by
  have eq := h.complement_count {a,b}
  have pair := (mem_powersetCard.mp (mem_filter.mp s.edge).1).2
  have no : restrict H {a,b} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,sub⟩ := mem_restrict.mp ht
    have := card_le_card sub
    rw [h.triple _ ht,pair] at this
    omega
  have un : unused H {a,b} = {{a,b}} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      obtain ⟨sp,cp⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
      exact eq_of_subset_of_card_le sp (by omega)
    · rintro rfl
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl,pair⟩,(mem_filter.mp s.edge).2⟩
  rw [sum_insert (by simpa using s.ne),sum_singleton,(h.low_degree hv hc s.left).1,
    (h.low_degree hv hc s.right).1,no,un,card_empty,card_singleton,pair,hc] at eq
  rw [show Nat.choose 2 2 = 1 by decide] at eq
  omega

theorem internal_sum : (restrict H X).card + (restrict H Y).card = 18 := by
  have ex := h.complement_count X
  have ey := h.complement_count Y
  have deg := h.degree_deficit hv hc (s.left_sub.trans sdiff_subset)
  have cp := (mem_powersetCard.mp (mem_filter.mp s.opposite).1).2
  rw [s.inside_low,cp,s.cx] at deg
  rw [(s.complements h).1,s.single_hole h hv,card_singleton,s.cx,
    show Nat.choose 11 2 = 55 by decide] at ex
  rw [(s.complements h).2,full_sum s.right_full,h.full_pairs hv s.right_full,
    card_empty,s.cy,show Nat.choose 10 2 = 45 by decide] at ey
  omega

theorem options (ha : alpha V H ≤ 8) (b17 : Min17 V H) (b15 : Min15 V H) :
    let u := (restrict H X).card
    let v := (restrict H Y).card
    alpha X (restrict H X) = 6 ∧ alpha Y (restrict H Y) = 6 ∧
      ((u = 12 ∧ v = 6) ∨ (u = 10 ∧ v = 8) ∨ (u = 11 ∧ v = 7)) := by
  obtain ⟨ax,ay⟩ := s.small_alpha h ha
  have eq := s.internal_sum h hv hc
  obtain ⟨_,_,ex,ey⟩ := side_counts h s.cx s.cy ax ay eq
  exact ⟨ex,ey,h.three_splits hv hc b17 b15 s.opposite (s.left_sub.trans sdiff_subset)
    (by rw [s.inside_low]) s.cx s.cy ax ay eq⟩

end Sides

end A401266Lean
