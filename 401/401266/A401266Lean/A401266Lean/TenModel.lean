import A401266Lean.TwinEnumeration

/-! The numbered eleven-point side for the (10,8) split. The five free pairs are computed inside this side only. Its occurrence as the unique representative is an external enumeration input. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace TenModel

def side : Points := {0,1,2,3,4,5,6,7,8,9,10}
def added : Points := {0,1,2}
def outer : Points := {3,4,5,6,7,8,9,10}
def internal : Family := {{3,4,5},{3,6,8},{4,7,8},{5,6,9},{3,7,9},{4,6,10},{5,7,10}}
def blocks : Family := {added,{1,8,10},{2,9,10}} ∪ internal
def holes : Family := {{3,10},{4,9},{5,8},{6,7},{8,9}}
def exchange : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 6
  | 8 => 9
  | 9 => 8
  | i => i

theorem involutive : Function.Involutive exchange := by
  intro i
  by_cases small : i ≤ 9
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · have fixed : exchange i = i := by unfold exchange; split <;> omega
    rw [fixed,fixed]

theorem symmetry : side.image exchange = side ∧ added.image exchange = added ∧
    rename exchange blocks = blocks := by decide +kernel

theorem masks :
    blocks.image (fun t => ∑ i ∈ t, (2:ℕ)^i) =
      {7,56,328,400,608,648,1104,1184,1282,1540} ∧
    added.image (fun i => (2:ℕ)^(10+i)) = {1024,2048,4096} ∧
    (2:ℕ)^13 = 8192 ∧ (2:ℕ)^14 = 16384 := by decide +kernel

theorem counts : side \ added = outer ∧ added ∈ blocks ∧
    degree blocks 0 = 1 ∧ degree blocks 1 = 2 ∧ degree blocks 2 = 2 ∧
    outer.card = 8 ∧ restrict blocks outer = internal ∧ internal.card = 7 ∧
    row blocks outer 0 = ∅ ∧ row blocks outer 1 = {{8,10}} ∧
    row blocks outer 2 = {{9,10}} := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem free_pairs : unused blocks outer = holes ∧ holes.card = 5 ∧
    unused internal outer = insert {8,10} (insert {9,10} holes) ∧
    (outer.powersetCard 2).card = 28 ∧
    ((outer.powersetCard 2) \ unused internal outer).card = 21 := by decide +kernel

theorem positions :
    outer.filter (fun j => ∀ t ∈ blocks, ¬ ({0,j} : Points) ⊆ t) = outer ∧
    outer.filter (fun j => ∀ t ∈ blocks, ¬ ({1,j} : Points) ⊆ t) = outer \ {8,10} ∧
    (outer \ {8,10} : Points).card = 6 := by decide +kernel

end TenModel

end A401266Lean
