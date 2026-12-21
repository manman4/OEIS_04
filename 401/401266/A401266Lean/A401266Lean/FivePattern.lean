import A401266Lean.Nonadjacent

/-! The eight incidence signatures on five blocks. Failure means that no third point completes a cover. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Five

def codes : Family := {{0},{0,1},{0,2},{3,4},{3,1},{3,2},{4,1},{4,2}}

def failures : Finset Family :=
  {{ {0}, {0,1} },{ {0}, {0,2} },{ {0}, {3,4} },{ {3,1}, {3,2} },{ {4,1}, {4,2} }}

theorem codes_size : codes.card = 8 := by decide +kernel

theorem codes_sub : ∀ t ∈ codes, t ⊆ range 5 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem fail_iff : ∀ a ∈ codes, ∀ b ∈ codes, a ≠ b →
    (({a,b} : Family) ∈ failures ↔ ¬ ∃ c ∈ codes, a ∪ b ∪ c = range 5) := by
  decide +kernel

def bad (a b : Points) := ({a,b} : Family) ∈ failures

instance (a b : Points) : Decidable (bad a b) := by unfold bad; infer_instance

set_option maxHeartbeats 2000000 in
theorem no_triangle : ∀ a ∈ codes, ∀ b ∈ codes, bad a b →
    ∀ c ∈ codes, bad a c → ¬ bad b c := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem no_square : ∀ a ∈ codes, ∀ b ∈ codes, a ≠ b →
    ∀ c ∈ codes, bad a c → bad b c → ∀ d ∈ codes, bad a d → bad b d → c = d := by
  decide +kernel

end Five

end A401266Lean
