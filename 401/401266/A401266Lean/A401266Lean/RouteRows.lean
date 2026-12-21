import A401266Lean.RouteBounds

/-! Each selected outer point is full and belongs to two triples lying wholly outside. Its seven matching edges omit exactly two points, both on the eleven-point side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
namespace Route
variable (g : Route Y (restrict H Y) D R E k)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include g
include s h hv

theorem sizes (hx : x ∈ R) :
    let T := coreSet a b X D
    (row H T x).card = 7 ∧ (omitted H T x).card = 2 := by
  obtain ⟨wm,_,dw⟩ := g.2.2.1 x hx
  have o : Oriented V H a b c d Y X := Or.inr s
  let T := coreSet a b X D
  have eq : V \ T = Y \ D := o.outside
  have ts : T ⊆ V := o.core_sub g.sub
  have rev : V \ (Y \ D) = T := by rw [← eq]; ext; simp; grind
  have cw : (Y \ D).card = 7 := by
    rw [card_sdiff_of_subset g.sub,s.cy,h.triple _ (mem_restrict.mp g.1).1]
  have ct : T.card = 16 := by rw [← rev,card_sdiff_of_subset (sdiff_subset.trans o.inside),hv,cw]
  have he := h.full_row hv (sdiff_subset.trans o.inside) wm (s.right_full (sdiff_subset wm))
  rw [rev,cw] at he
  rw [restrict_again H sdiff_subset] at dw
  have out : x ∈ V \ T := by rw [eq]; exact wm
  have m := h.row_pairs (mem_sdiff.mp out).2
  have num : (row H T x).card = 7 := by omega
  refine ⟨num,?_⟩
  rw [omitted,card_sdiff_of_subset m.union_sub,m.union_card,num,ct]

theorem omitted_sub (hx : x ∈ R) :
    omitted H (coreSet a b X D) x ⊆ X := by
  have wm := (g.2.2.1 x hx).1
  have o : Oriented V H a b c d Y X := Or.inr s
  let T := coreSet a b X D
  have out : x ∈ V \ T := by unfold T; rw [o.outside]; exact wm
  have ts : T ⊆ V := o.core_sub g.sub
  have used : ∀ v ∈ T, v ∈ neighbors H V x := by
    intro v mv
    have ne : v ≠ x := fun eq => (mem_sdiff.mp out).2 (eq ▸ mv)
    exact (h.neighbor_iff ne).mpr (h.full_used hv (s.right_full (sdiff_subset wm)) (ts mv) ne)
  intro z hz
  have zt : z ∈ T := sdiff_subset hz
  obtain ⟨y,hy,_,ht⟩ := (h.omission_tag out used zt).mp hz
  by_contra nz
  have sub : ({z,x,y} : Points) ⊆ V \ X := by
    have other : V \ T ⊆ V \ X := sdiff_subset_sdiff (Subset.refl _) (fun _ m => Oriented.core_mem m)
    exact insert_subset (mem_sdiff.mpr ⟨ts zt,nz⟩) (insert_subset (other out)
      (singleton_subset_iff.mpr (other hy)))
  have m := mem_restrict.mpr ⟨ht,sub⟩
  rw [(s.complements h).1] at m
  have zw := g.through hx _ m (by simp) (mem_insert_self _ _)
  rw [← o.outside] at zw
  exact (mem_sdiff.mp zw).2 zt

end Route
end SevenRoutes

end A401266Lean
