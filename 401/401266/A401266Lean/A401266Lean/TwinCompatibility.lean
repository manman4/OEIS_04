import A401266Lean.TwinLeaves

/-! The two triples of peripheral points each require three mutually compatible rows, all compatible with the central row. Rows across the triples are edge-disjoint. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h

theorem compatibility (ha : alpha V H ≤ 8) :
    let T := coreSet a b X D
    (∀ w ∈ P ∪ Q, CompatibleRows H T z w) ∧
    (∀ R ∈ ({P,Q} : Family), ∀ i ∈ R, ∀ j ∈ R, i ≠ j → CompatibleRows H T i j) ∧
    (∀ i ∈ P, ∀ j ∈ Q, Disjoint (row H T i) (row H T j)) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have pair {R : Points} (hr : R ∈ restrict (restrict H Y) (Y \ D)) :
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → CompatibleRows H (coreSet a b X D) i j := by
    intro i hi j hj ne
    exact h.outer_block ha (g.core_sub s) (mem_restrict.mp (mem_restrict.mp hr).1).1
      (by rw [o.outside]; exact (mem_restrict.mp hr).2) hi hj ne
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have ne := (mem_erase.mp (g.union ▸ hw : w ∈ (Y \ D).erase z)).1
    obtain ⟨R,hr,hz,hw'⟩ := (((h.restrictTo Y).restrictTo (Y \ D)).neighbor_iff ne).mp
      (by rw [g.near]; exact hw)
    exact pair hr z hz w hw' ne.symm
  · intro R hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact pair g.left
    · exact pair g.right
  · intro i hi j hj
    have out : i ∈ V \ coreSet a b X D := by rw [o.outside]; exact (mem_restrict.mp g.left).2 hi
    exact h.rows_disjoint (mem_sdiff.mp out).2 (fun e => disjoint_left.mp g.sep hi (e.symm ▸ hj))

end TwinGroups

end A401266Lean
