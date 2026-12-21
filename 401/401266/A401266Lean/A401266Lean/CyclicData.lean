import A401266Lean.Cover
import A401266Lean.Relabel

/-! A cyclic Steiner triple system on 19 points. Outside the point set
the permutations below act as the identity. -/

namespace A401266Lean.Cyclic
open Finset

def V : Points := range 19

def base : Family := {{0,1,4}, {0,2,12}, {0,5,13}}

def shift (r x : ℕ) := if x < 19 then (x + r) % 19 else x

def rot (x : ℕ) := if x < 19 then (7*x) % 19 else x

def blocks : Family := V.biUnion fun r => rename (shift r) base

def diff (x y : ℕ) := (19 + y - x) % 19

def offsets : List ℕ := [0,4,12,18,1,13,11,9,14,7]

def third (x y : ℕ) :=
  let d := diff x y
  if d ≤ 9 then shift (offsets[d]?.getD 0) x
  else shift (offsets[19-d]?.getD 0) y

def directed : Finset (Points × ℕ × ℕ) :=
  base.biUnion fun t => (t ×ˢ t).filter (fun p => p.1 ≠ p.2) |>.image (fun p => (t,p))

theorem all_differences : directed.card = 18 ∧
    directed.image (fun p => diff p.2.1 p.2.2) = V.erase 0 := by decide +kernel

theorem unique_differences : ∀ d ∈ V.erase 0,
    (directed.filter fun p => diff p.2.1 p.2.2 = d).card = 1 := by decide +kernel

theorem number_of_blocks : blocks.card = 57 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem system : System V blocks := by
  constructor <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem third_mem : ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
    insert (third x y) ({x,y} : Points) ∈ blocks := by decide +kernel

theorem complete : CompleteOn blocks V := by
  intro p hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  have ht := third_mem x (hs (mem_insert_self _ _)) y (hs (by simp)) hxy
  exact ⟨_,system.inside _ ht (mem_insert_self _ _),ht⟩

end A401266Lean.Cyclic
