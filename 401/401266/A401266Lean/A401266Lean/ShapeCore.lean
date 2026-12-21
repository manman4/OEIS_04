import A401266Lean.ShapeGrades
import A401266Lean.RouteBounds
import A401266Lean.RouteEncoding
import A401266Lean.TwinOrder
import A401266Lean.SideExchange

/-! The initial triple is a route of degree sum six. Both kinds of rows and the degree bounds of the core follow from the side identities. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

theorem Pattern.route (m : Pattern Y G D E w L) : Route Y G D ∅ ∅ 6 := by
  obtain ⟨_,dc,_,_,_,deg,_,ins,_⟩ := m
  have mem : D ∈ restrict G (kept D E w) := by
    rw [ins,inside]
    split <;> simp
  refine ⟨(mem_restrict.mp mem).1,?_,by simp,by simp⟩
  calc
    _ = ∑ _i ∈ D, (2 : ℕ) := sum_congr rfl fun i hi => deg i (mem_union_left _ hi)
    _ = 6 := by simp [dc]

theorem Pattern.core (m : Pattern Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 11) (floor15 : Min15 V H) :
    let T := coreSet a b X D
    let G := restrict H T
    T.card = 16 ∧ G.card = 24 ∧
    (∀ i ∈ X, 3 ≤ degree G i ∧ degree G i ≤ 7) ∧
    (X.filter fun i => degree G i = 3).card ≤ 2 := by
  obtain ⟨ct,cg,bd,lim⟩ := m.route.bounds s h hv hc cx floor15
  exact ⟨ct,cg,fun i hi => ⟨(bd i hi).1,by have := (bd i hi).2; omega⟩,lim⟩

theorem Pattern.internal (m : Pattern Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) :
    (∀ i ∈ D ∪ E, (row H X i).card = 2) ∧ (row H X w).card = 3 := by
  obtain ⟨sy,_,_,_,_,deg,dw,_⟩ := m
  exact ⟨fun i hi => (s.route_choice h hv hc (sy (mem_insert_of_mem hi))).2.2.1.trans (deg i hi),
    (s.route_choice h hv hc (sy (mem_insert_self _ _))).2.2.1.trans dw⟩

end LastShapes

end A401266Lean
