import A401266Lean.RouteTransport

/-! For the four routes the core has sixteen points and 22 or 23 blocks. The possible degree-three points are confined to the two opposite endpoints. -/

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

theorem sub : D ⊆ Y := (mem_restrict.mp g.1).2

theorem through (hx : x ∈ R) :
    ∀ t ∈ restrict H Y, x ∈ t → t ⊆ Y \ D := by
  obtain ⟨_,dg,dw⟩ := g.2.2.1 x hx
  have sub : (restrict (restrict H Y) (Y \ D)).filter (fun t => x ∈ t) ⊆
      (restrict H Y).filter (fun t => x ∈ t) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_restrict.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have eq := eq_of_subset_of_card_le sub (dg.trans dw.symm).le
  intro t ht xt
  have m : t ∈ (restrict H Y).filter (fun t => x ∈ t) := mem_filter.mpr ⟨ht,xt⟩
  rw [← eq] at m
  exact (mem_restrict.mp (mem_filter.mp m).1).2

include s h hv hc
theorem bounds (cx : (restrict H X).card = 11) (floor15 : Min15 V H) :
    let T := coreSet a b X D
    let G := restrict H T
    T.card = 16 ∧ G.card = 18 + k ∧
    (∀ x ∈ X, 3 ≤ degree G x ∧ degree G x ≤ G.card - 17) ∧
    (X.filter fun x => degree G x = 3).card ≤ 2 := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨nt,mt⟩ := o.core_count h hv hc g.1
  rw [s.cx] at nt
  rw [cx,s.cy,g.2.1] at mt
  refine ⟨nt,mt,?_,?_⟩
  · intro i hi
    have er := (h.restrictTo (coreSet a b X D)).erase_count i
    rw [restrict_again H (erase_subset _ _)] at er
    have low := floor15 _ ((erase_subset i _).trans (o.core_sub g.sub))
      (by rw [card_erase_of_mem (Oriented.core_mem hi),nt])
    exact ⟨(o.core_degree h hv hc g.1 hi).1,by omega⟩
  · have sb : (X.filter fun x => degree (restrict H (coreSet a b X D)) x = 3) ⊆
        ({c,d} : Points) := by
      intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      exact (o.core_degree h hv hc g.1 m).2.2 nt e
    exact (card_le_card sb).trans (mem_powersetCard.mp (mem_filter.mp s.opposite).1).2.le

end Route
end SevenRoutes

end A401266Lean
