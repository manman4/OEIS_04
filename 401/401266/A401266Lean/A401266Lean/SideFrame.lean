import A401266Lean.CutSquare

/-! The two sides avoid both links. Both endpoints of the opposite edge are in the eleven-point side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {X Y W : Points}

structure Sides (V : Points) (H : Family) (a b c d : ℕ) (X Y : Points) : Prop
    extends SquareFrame V H a b c d where
  eq : X ∪ Y = V \ {a,b}
  dis : Disjoint X Y
  cx : X.card = 11
  cy : Y.card = 10
  ends : ({c,d} : Points) ⊆ X
  ax : Free (row H (V \ {a,b}) a) X
  ay : Free (row H (V \ {a,b}) a) Y
  bx : Free (row H (V \ {a,b}) b) X
  byFree : Free (row H (V \ {a,b}) b) Y

theorem System.sides (h : System V H) (hv : V.card = 23) (g : SquareFrame V H a b c d) :
    ∃ X Y, Sides V H a b c d X Y := by
  let W := V \ ({a,b} : Points)
  have cw : W.card = 21 := by
    unfold W
    rw [card_sdiff_of_subset g.sub,hv,card_eq_two.mpr ⟨_,_,g.ne,rfl⟩]
  have na : a ∉ W := by simp [W]
  have nb : b ∉ W := by simp [W]
  have sub : ({c,d} : Points) ⊆ W := by
    rw [← g.rest]
    exact sdiff_subset_sdiff sdiff_subset (Subset.refl _)
  obtain ⟨X,Y,e,dis,cx,cy,dx,cx',ax,ay,bx,by'⟩ :=
    (h.row_pairs na).odd_bisect (h.row_pairs nb) cw na (sub (by simp)) (sub (by simp))
      (unmatched g.first W) (unmatched g.second W)
  exact ⟨X,Y,g,e,dis,cx,cy,insert_subset cx' (singleton_subset_iff.mpr dx),ax,ay,bx,by'⟩

namespace Sides
variable (s : Sides V H a b c d X Y)
include s

theorem left_sub : X ⊆ V \ {a,b} := by rw [← s.eq]; exact subset_union_left

theorem right_sub : Y ⊆ V \ {a,b} := by rw [← s.eq]; exact subset_union_right

theorem inside_low : X ∩ deficient23 V H = {c,d} := by
  rw [← s.rest]
  exact Subset.antisymm (fun _ hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,
    (mem_sdiff.mp (s.left_sub (mem_inter.mp hz).1)).2⟩)
    (subset_inter (by rw [s.rest]; exact s.ends) sdiff_subset)

theorem right_full : Y ⊆ fullPoints V H := by
  intro y hy
  obtain ⟨yv,hn⟩ := mem_sdiff.mp (s.right_sub hy)
  by_contra nf
  have hm : y ∈ deficient23 V H \ {a,b} := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,nf⟩,hn⟩
  rw [s.rest] at hm
  exact disjoint_left.mp s.dis (s.ends hm) hy

theorem small_alpha (h : System V H) (ha : alpha V H ≤ 8) :
    alpha X (restrict H X) ≤ 6 ∧ alpha Y (restrict H Y) ≤ 6 := by
  have e (Z : Points) := h.side_alpha (A := Z) (W := V \ {a,b}) (sdiff_subset s.left) (sdiff_subset s.right) s.ne s.edge
  have ax := e X s.left_sub sdiff_subset (by simp) (by simp) s.ax s.bx
  have ay := e Y s.right_sub sdiff_subset (by simp) (by simp) s.ay s.byFree
  omega

end Sides

end A401266Lean
