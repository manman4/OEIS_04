import A401266Lean.SideFrame

/-! Adding both endpoints of the unused pair to one side introduces no new blocks. Within the larger side exactly the opposite pair is unused. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {X Y W : Points}

theorem System.add_roots (h : System V H) (e : ({a,b} : Points) ∈ unused H V)
    (sub : T ⊆ W) (fa : Free (row H W a) T) (fb : Free (row H W b) T) :
    restrict H (insert a (insert b T)) = restrict H T := by
  refine Subset.antisymm ?_ (restrict_mono H ((subset_insert _ _).trans (subset_insert _ _)))
  intro t ht
  obtain ⟨he,st⟩ := mem_restrict.mp ht
  by_cases ss : t ⊆ T
  · exact mem_restrict.mpr ⟨he,ss⟩
  have free : Free H (t ∩ T) := by
    intro p hp sp
    have eq := eq_of_subset_of_card_le (sp.trans inter_subset_left)
      (by rw [h.triple _ he,h.triple _ hp])
    exact ss (eq ▸ sp.trans inter_subset_right)
  have bad := h.unused_extend e (inter_subset_right.trans sub) free
    (fa.subset inter_subset_right) (fb.subset inter_subset_right)
  apply (bad t he ?_).elim
  intro z hz
  have := st hz
  simp only [mem_insert,mem_inter] at this ⊢
  grind

namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H)
include s h

theorem complements :
    restrict H (V \ X) = restrict H Y ∧ restrict H (V \ Y) = restrict H X := by
  have sx := s.left_sub
  have sy := s.right_sub
  have av : a ∈ V := sdiff_subset s.left
  have bv : b ∈ V := sdiff_subset s.right
  have e (z : ℕ) := Finset.ext_iff.mp s.eq z
  have dis := disjoint_left.mp s.dis
  have ex : V \ X = insert a (insert b Y) := by
    ext z
    have := e z
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton] at this ⊢
    grind
  have ey : V \ Y = insert a (insert b X) := by
    ext z
    have := e z
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton] at this ⊢
    grind
  rw [ex,ey]
  exact ⟨h.add_roots s.edge sy s.ay s.byFree,h.add_roots s.edge sx s.ax s.bx⟩

theorem single_hole (hv : V.card = 23) : unused H X = {{c,d}} := by
  have cp := (mem_powersetCard.mp (mem_filter.mp s.opposite).1).2
  ext p
  rw [mem_singleton]
  constructor
  · intro hp
    obtain ⟨pp,no⟩ := mem_filter.mp hp
    obtain ⟨sp,sz⟩ := mem_powersetCard.mp pp
    have he : p ∈ unused H V := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sp.trans (s.left_sub.trans sdiff_subset),sz⟩,no⟩
    have sub := subset_inter sp (mem_powersetCard.mp (h.holes_in_low hv he)).1
    rw [s.inside_low] at sub
    exact eq_of_subset_of_card_le sub (by omega)
  · rintro rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.ends,cp⟩,(mem_filter.mp s.opposite).2⟩

end Sides

end A401266Lean
