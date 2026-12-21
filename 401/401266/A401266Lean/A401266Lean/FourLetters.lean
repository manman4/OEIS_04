import A401266Lean.Links

/-! A partial triple system on the four vertices, six unoriented edges and
twelve directed edges of a tetrahedron. The labels need not be consecutive. -/

namespace A401266Lean.FourLetters
open Finset

def I : Points := range 4

def edge (i j : ℕ) := 4 + 4 * min i j + max i j
def arr (i j : ℕ) := 20 + 4*i + j

def pairs (g : ℕ → ℕ → ℕ) := I.biUnion fun i => (I.erase i).image (g i)

def E := pairs edge
def D := pairs arr
def V := I ∪ E ∪ D

theorem point_types : I.card = 4 ∧ E.card = 6 ∧ D.card = 12 ∧
    I ∩ E = ∅ ∧ I ∩ D = ∅ ∧ E ∩ D = ∅ ∧ V.card = 22 := by decide +kernel

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def orders : Finset Quad :=
  I.biUnion fun i => (I.erase i).biUnion fun j =>
    ((I.erase i).erase j).biUnion fun k =>
      (((I.erase i).erase j).erase k).image fun l => (i,j,k,l)

theorem order_count : orders.card = 24 := by decide +kernel

def rule (r : ℕ) (q : Quad) : Points :=
  let (i,j,k,l) := q
  match r with
  | 1 => {i,j,edge i j}
  | 2 => {i,arr j k,arr j l}
  | 3 => {j,arr i j,edge k l}
  | 4 => {arr i j,edge j k,edge j l}
  | 5 => {edge i j,arr i j,arr j i}
  | 6 => {edge i j,arr i k,arr j l}
  | 7 => {arr i j,arr k j,arr l j}
  | 8 => {arr i j,arr j k,arr k i}
  | _ => ∅

def rules (r : ℕ) : Family := orders.image (rule r)
def blocks : Family := ((range 9).erase 0).biUnion rules

theorem rule_counts : (rules 1).card = 6 ∧ (rules 2).card = 12 ∧
    (rules 3).card = 12 ∧ (rules 4).card = 12 ∧ (rules 5).card = 6 ∧
    (rules 6).card = 12 ∧ (rules 7).card = 4 ∧ (rules 8).card = 8 ∧
    blocks.card = 72 := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem system : System V blocks := by
  constructor <;> decide +kernel

end A401266Lean.FourLetters
