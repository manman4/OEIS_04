import A401266Lean.ShapeRebuild

/-! Each recorded block has a unique grade, and within each row family its index and pair can be read back from the block. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

theorem read_back (sep : Disjoint S B) (hi : x ∈ S) (hp : T ∈ row H B x) :
    insert x T ∩ S = {x} ∧ insert x T ∩ B = T := by
  have sub := (mem_row.mp hp).1
  constructor
  · ext z
    have no : z ∈ T → z ∉ S := fun hz => disjoint_right.mp sep (sub hz)
    simp only [mem_insert,mem_inter,mem_singleton]
    grind
  · ext z
    have no := disjoint_left.mp sep hi
    have le : z ∈ T → z ∈ B := fun hz => sub hz
    simp only [mem_insert,mem_inter]
    grind

theorem grades (h : System V H) (sep : Disjoint S B) (T : Points) :
    (T ∈ restrict H B → (T ∩ S).card = 0) ∧
    (T ∈ liftRows H S B → (T ∩ S).card = 1) ∧
    (T ∈ liftRows H B S → (T ∩ S).card = 2) ∧
    (T ∈ restrict H S → (T ∩ S).card = 3) := by
  refine ⟨?_,fun m => (lift_grade m sep).1,fun m => (lift_grade m sep.symm).2,?_⟩
  · intro m
    exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left (mem_restrict.mp m).2 sep.symm))
  · intro m
    rw [inter_eq_left.mpr (mem_restrict.mp m).2,h.triple _ (mem_restrict.mp m).1]

end LastShapes

end A401266Lean
