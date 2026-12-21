import A401266Lean.RoutePairs

/-! Different route vertices determine different edge-disjoint rows, including opposite vertices of a square. Along the route, compatibility also requires a joint cover of the independent seven-sets. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
namespace Route
variable (g : Route Y (restrict H Y) D R E k)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
include g
include s h

theorem separate (hx : x ∈ R) (ne : x ≠ y) :
    Disjoint (row H (coreSet a b X D) x) (row H (coreSet a b X D) y) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have out : x ∈ V \ coreSet a b X D := by rw [o.outside]; exact (g.2.2.1 x hx).1
  exact h.rows_disjoint (mem_sdiff.mp out).2 ne

theorem adjacent (ha : alpha V H ≤ 8) (edge : ({x,y} : Points) ∈ E) :
    CompatibleRows H (coreSet a b X D) x y := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨_,sz,t,ht,sub⟩ := g.2.2.2 _ edge
  have ne : x ≠ y := by rintro rfl; simp at sz
  exact h.outer_block ha (o.core_sub g.sub) (mem_restrict.mp (mem_restrict.mp ht).1).1
    (by rw [o.outside]; exact (mem_restrict.mp ht).2)
    (sub (by simp)) (sub (by simp)) ne

include hv
theorem injective : Set.InjOn (row H (coreSet a b X D)) R := by
  intro i hi j _ eq
  by_contra ne
  have num := (g.sizes s h hv hi).1
  obtain ⟨p,mp⟩ := card_pos.mp (by omega : 0 < (row H (coreSet a b X D) i).card)
  exact disjoint_left.mp (g.separate s h hi ne) mp (eq ▸ mp)

end Route

def Pattern (R : Points) (E : Family) (k : ℕ) (rank : ℕ → ℕ) : Prop :=
  ∃ i ∈ R, ∃ j ∈ R, ∃ l ∈ R, rank j < rank l ∧
    ({i,j} : Points) ∈ E ∧ ({i,l} : Points) ∈ E ∧
    (k = 4 ∨ (k = 5 ∧ (({j,l} : Points) ∈ E ∨
      ∃ u ∈ R, u ≠ i ∧ u ≠ j ∧ u ≠ l ∧ ({j,u} : Points) ∈ E ∧ ({l,u} : Points) ∈ E)))

theorem pattern_order {i j l : ℕ} (hi : i ∈ R) (hj : j ∈ R) (hl : l ∈ R)
    (ij : ({i,j} : Points) ∈ E) (il : ({i,l} : Points) ∈ E)
    (endpoints : k = 4 ∨ (k = 5 ∧ (({j,l} : Points) ∈ E ∨
      ∃ u ∈ R, u ≠ i ∧ u ≠ j ∧ u ≠ l ∧ ({j,u} : Points) ∈ E ∧ ({l,u} : Points) ∈ E)))
    (rank : ℕ → ℕ) (diff : rank j ≠ rank l) : Pattern R E k rank := by
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact ⟨i,hi,j,hj,l,hl,lt,ij,il,endpoints⟩
  refine ⟨i,hi,l,hl,j,hj,gt,il,ij,?_⟩
  rcases endpoints with m|⟨m,adj|⟨u,hu,a,b,c,d,e⟩⟩
  · exact .inl m
  · exact .inr ⟨m,.inl (by rw [pair_comm]; exact adj)⟩
  · exact .inr ⟨m,.inr ⟨u,hu,a,c,b,e,d⟩⟩

end SevenRoutes

end A401266Lean
