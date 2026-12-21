import A401266Lean.Links

/-! The order-15 construction. Label column x in row i by 5i+x.
Only subsets of the five columns are used for the local case splits. -/

namespace A401266Lean.Rows
open Finset

def mid (x y : ℕ) := (3 * (x + y)) % 5

def through (i x y : ℕ) : Points :=
  {5*i+x, 5*i+y, 5*((i+1)%3) + mid x y}

def vertical (x : ℕ) : Points := {x, 5+x, 10+x}

def blocks : Family :=
  (range 5).image vertical ∪ (range 3).biUnion fun i =>
    (range 5).biUnion fun x => ((range 5).erase x).image (through i x)

set_option maxHeartbeats 4000000 in
theorem system : System (range 15) blocks := by
  constructor <;> decide +kernel

theorem number_of_blocks : blocks.card = 35 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem complete : CompleteOn blocks (range 15) := by
  unfold CompleteOn
  decide +kernel

def slice (S : Points) (i : ℕ) : Points := (range 5).filter fun x => 5*i+x ∈ S

abbrev follows (X Y : Points) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → mid x y ∉ Y

abbrev noColumn (X Y Z : Points) : Prop := ∀ x ∈ X, x ∈ Y → x ∉ Z


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem sizes : ∀ X ∈ (range 5).powerset, ∀ Y ∈ (range 5).powerset,
    follows X Y → (X.card ≤ 2 ∨
      (X.card = 3 ∧ Y.card ≤ 2) ∨ (4 ≤ X.card ∧ Y.card = 0)) ∧
      (Y.card = 5 → X.card ≤ 1) ∧ (Y.card = 4 → X.card ≤ 2) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem no322 : ∀ X ∈ (range 5).powersetCard 3,
    ∀ Y ∈ (range 5).powersetCard 2, ∀ Z ∈ (range 5).powersetCard 2,
    ¬ (follows X Y ∧ follows Y Z ∧ follows Z X ∧ noColumn X Y Z) := by
  decide +kernel

end A401266Lean.Rows
