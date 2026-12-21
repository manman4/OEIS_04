import A401266Lean.FourLetters

/-! Pair types in the four-letter construction. The last entry of a row
is the proposed completion. Missing pairs are recorded separately. -/

namespace A401266Lean.FourLetters
open Finset

def gaps (q : Quad) : Family :=
  let (i,j,k,l) := q
  {{edge i j,edge k l},{arr i j,i}}

def table (q : Quad) : Finset (Points × ℕ) :=
  let (i,j,k,l) := q
  {({i,j},edge i j), ({i,edge i j},j), ({i,edge j k},arr l i),
   ({edge i j,edge i k},arr l i), ({arr i j,j},edge k l),
   ({arr i j,k},arr i l), ({arr i j,edge i j},arr j i),
   ({arr i j,edge i k},arr k l), ({arr i j,edge j k},edge j l),
   ({arr i j,edge k l},j), ({arr i j,arr i k},l), ({arr i j,arr j i},edge i j),
   ({arr i j,arr k l},edge i k), ({arr i j,arr k j},arr l j),
   ({arr i j,arr j k},arr k i)}

/- The indices below are witnesses only. The kernel checks the chosen order
and the membership of the input pair for each x < y in V. -/
private def witnesses : List (List ℕ) :=
  [[0,7,13,19,0,1,3,5,0,0,2,4,0,0,0,5,0,0,0,0,0,1,3,5,7,0,8,10,13,14,0,16,19,20,22],
   [0,0,15,21,0,7,8,10,0,0,9,11,0,0,0,11,0,0,0,0,0,1,2,4,7,0,9,11,12,15,0,17,18,21,23],
   [0,0,0,23,0,14,13,16,0,0,15,17,0,0,0,17,0,0,0,0,0,0,3,5,6,0,9,11,13,15,0,17,19,21,23],
   [0,0,0,0,0,20,22,19,0,0,23,21,0,0,0,23,0,0,0,0,0,1,3,5,7,0,9,11,13,15,0,17,19,21,23],
   [],
   [0,0,0,0,0,0,2,4,0,0,8,10,0,0,0,23,0,0,0,0,0,1,2,4,7,0,8,10,12,14,0,17,18,20,23],
   [0,0,0,0,0,0,0,5,0,0,14,21,0,0,0,16,0,0,0,0,0,0,3,5,6,0,8,11,13,14,0,16,19,21,22],
   [0,0,0,0,0,0,0,0,0,0,19,20,0,0,0,22,0,0,0,0,0,1,3,5,7,0,9,10,13,15,0,16,19,20,22],
   [],
   [],
   [0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,17,0,0,0,0,0,0,2,5,6,0,9,11,12,15,0,17,19,21,23],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,1,3,4,7,0,9,11,13,15,0,17,18,21,23],
   [],
   [],
   [],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,5,7,0,9,11,13,15,0,17,19,21,23],
   [],
   [],
   [],
   [],
   [],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,7,0,0,1,12,14,0,16,18,20,22],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,0,8,10,13,2,0,3,19,20,22],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,8,10,13,14,0,16,19,4,5],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,10,12,14,0,17,18,20,23],
   [],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,8,15,0,9,18,21,23],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15,0,17,10,21,11],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,16,19,21,22],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,19,21,23],
   [],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,17,23],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,22],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23],
   []]

private def hint (x y : ℕ) : Quad :=
  let labels : List Quad := [(0,1,2,3),
    (0,1,3,2),
    (0,2,1,3),
    (0,2,3,1),
    (0,3,1,2),
    (0,3,2,1),
    (1,0,2,3),
    (1,0,3,2),
    (1,2,0,3),
    (1,2,3,0),
    (1,3,0,2),
    (1,3,2,0),
    (2,0,1,3),
    (2,0,3,1),
    (2,1,0,3),
    (2,1,3,0),
    (2,3,0,1),
    (2,3,1,0),
    (3,0,1,2),
    (3,0,2,1),
    (3,1,0,2),
    (3,1,2,0),
    (3,2,0,1),
    (3,2,1,0)]
  let index := ((witnesses[x]?.getD [])[y]?).getD 0
  labels[index]?.getD (0,0,0,0)

set_option maxHeartbeats 5000000 in
private theorem check_hint : ∀ x ∈ V, ∀ y ∈ V, x < y →
    hint x y ∈ orders ∧ (({x,y} : Points) ∈ gaps (hint x y) ∨
    ∃ e ∈ table (hint x y), e.1 = ({x,y} : Points)) := by decide +kernel

theorem classified : ∀ p ∈ V.powersetCard 2,
    ∃ q ∈ orders, p ∈ gaps q ∨ ∃ e ∈ table q, e.1 = p := by
  intro p hp
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  have hx := hs (mem_insert_self _ _)
  have hy := hs (by simp : y ∈ ({x,y} : Points))
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ⟨_,check_hint x hx y hy h⟩
  · rw [show ({x,y} : Points) = {y,x} by ext; simp [or_comm]]
    exact ⟨_,check_hint y hy x hx h⟩

end A401266Lean.FourLetters
