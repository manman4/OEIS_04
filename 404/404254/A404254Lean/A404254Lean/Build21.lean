import A404254Lean.Upper17
import A404254Lean.Labels

/-! Three rows of seven labels. Only simultaneous translation of
the subscripts is used. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def allV : Vertices := range 21
def A : Vertices := range 7
def B : Vertices := (range 14) \ A
def C : Vertices := allV \ range 14
def AC : Vertices := A ∪ C
def step (i j : ℕ) := (j%7 + 7 - i%7)%7
def far (d : ℕ) := d == 3 || d == 4
def middle (d : ℕ) := d == 2 || d == 5
def diffSet (d : ℕ) := d == 0 || d == 1 || d == 3

def joins (i j : ℕ) : Bool :=
  let d := step i j
  if i < 7 then
    if j < 7 then !far d else if j < 14 then d != 5 && d != 6 else diffSet d
  else if i < 14 then 7 ≤ j && j < 14 && far d
  else if j < 7 then false else if j < 14 then d != 0 && d != 5 else !middle d

def edge (i j : ℕ) : Bool := i != j && (joins i j || joins j i)

def G : Graph where
  adj i j := edge i j
  symm := by intro i j; simp [edge,ne_comm,or_comm]
  loop := by intro i; simp [edge]

def rot (i : ℕ) := (i/7)*7 + (i+1)%7

set_option maxHeartbeats 2000000 in
theorem rot_table : ∀ i j : Fin 21,
    (rot i = rot j → i = j) ∧ rot i < 21 ∧ rot i / 7 = i.val / 7 ∧
    step (rot i) (rot j) = step i j ∧ edge (rot i) (rot j) = edge i j := by
  decide +kernel

theorem translation : Relabel G G allV rot := by
  constructor
  · intro i hi j hj e
    exact congrArg Fin.val ((rot_table ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩).1 e)
  · intro i hi j hj
    change edge (rot i) (rot j) = true ↔ edge i j = true
    exact iff_of_eq (congrArg (· = true)
      (rot_table ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩).2.2.2.2)

theorem on_rows : ∀ i j : Fin 7,
    let d := step i j
    (edge i j = true ↔ i ≠ j ∧ far d = false) ∧
    (edge (7+i.val) (7+j.val) = true ↔ far d = true) ∧
    (edge (14+i.val) (14+j.val) = true ↔ i ≠ j ∧ middle d = false) ∧
    (edge i (7+j.val) = true ↔ d ≠ 5 ∧ d ≠ 6) ∧
    (edge (14+i.val) (7+j.val) = true ↔ d ≠ 0 ∧ d ≠ 5) ∧
    (edge i (14+j.val) = true ↔ diffSet d = true) := by
  decide +kernel

theorem rows (x : ℕ) :
    (x ∈ A ↔ x < 7) ∧ (x ∈ B ↔ 7 ≤ x ∧ x < 14) ∧ (x ∈ C ↔ 14 ≤ x ∧ x < 21) := by
  simp [A,B,C,allV,and_comm]

theorem partition : AC = allV \ B := by
  ext i
  simp only [A,B,C,AC,allV,mem_sdiff,mem_union,mem_range]
  omega

theorem split {u : Vertices} (h : u ⊆ allV) :
    u \ B ⊆ AC ∧ (u \ B).card + (u ∩ B).card = u.card := by
  rw [partition]
  exact ⟨fun _ m => mem_sdiff.mpr ⟨h (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩,
    card_sdiff_add_card_inter ..⟩

end A404254Lean.TwentyOne
