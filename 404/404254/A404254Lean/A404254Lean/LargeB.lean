import A404254Lean.MiddleEdge

/-! Translation representatives of long selections in the cyclic
order 0,3,6,2,5,1,4 of B. Both gaps around the isolated point in
the three-vertex path case are retained. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def prev (x : ℕ) := 7+(x+4)%7
def starts (s : Vertices) := s.filter fun x => prev x ∉ s
def path4 : Vertices := {7,10,13,9}
def path3L : Vertices := {7,10,13,12}
def path3R : Vertices := {7,10,13,8}
def edges2 : Vertices := {7,10,9,12}
def edge1 : Vertices := {7,10,8,9}
def path5 : Vertices := {7,10,13,9,12}
def path4one : Vertices := {7,10,13,9,8}
def path32 : Vertices := {7,10,13,12,8}
def sixB : Vertices := {7,8,9,10,12,13}

def fourTypes : Finset Vertices := {path4,path3L,path3R,edges2,edge1}
def fiveTypes : Finset Vertices := {path5,path4one,path32}

set_option maxHeartbeats 5000000 in
theorem components :
    (∀ x ∈ B, ∀ y ∈ B, edge x y = true ↔ prev x = y ∨ prev y = x) ∧
    (∀ s ∈ B.powerset, (starts s).card ≤ (B \ s).card) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem many_shapes :
    (∀ s ∈ B.powerset, s.card = 4 → ∃ k ∈ range 7, roll s k ∈ fourTypes) ∧
    (∀ s ∈ B.powerset, s.card = 5 → ∃ k ∈ range 7, roll s k ∈ fiveTypes) ∧
    (∀ s ∈ B.powerset, 6 ≤ s.card → ∃ k ∈ range 7, sixB ⊆ roll s k) := by
  decide +kernel

theorem path_4_data :
    allowed path4 AC = {1,4} ∧ missed 1 = {7,13} ∧ missed 4 = {10,9} ∧
    edge 10 13 = true := by decide +kernel

theorem path_3_data :
    allowed {7,10,13} AC = {1,4,5,17,19} ∧
    (∀ x ∈ ({2,14,16} : Vertices), x ∈ coveredPair AC 10 13) := by
  decide +kernel

theorem two_edges_data :
    allowed edges2 AC = {16,14,4,19} ∧ missed 16 = {7,9} ∧ missed 14 = {7,12} ∧
    missed 4 = {9,10} ∧ missed 19 = {10,12} ∧ ¬thinLink {4,19,7} := by
  decide +kernel

theorem one_edge_data : ¬thinLink {14,17,9} ∧ b03 ⊆ edge1 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem four_bounds : ∀ s ∈ fourTypes, Cap s AC 3 := by
  unfold Cap
  decide +kernel

theorem five_bounds :
    (allowed path5 AC).card ≤ 1 ∧ (allowed path4one AC).card ≤ 2 ∧
    (allowed path32 AC).card ≤ 2 ∧ ∀ s ∈ fiveTypes, (allowed s AC).card ≤ 2 := by
  decide +kernel

theorem six_bounds :
    allowed sixB AC = ∅ ∧ sixB = {7,10,13,9,12,8} ∧
    edge 7 10 = true ∧ edge 13 9 = true ∧ edge 12 8 = true := by
  decide +kernel

variable {u : Vertices}

theorem large_bound (h : u ⊆ allV) (t : ¬G.tri u) (l : 4 ≤ (u ∩ B).card) :
    (u \ B).card + (u ∩ B).card ≤ 7 ∧ (6 ≤ (u ∩ B).card → (u \ B).card = 0) := by
  have sub : u ∩ B ∈ B.powerset := mem_powerset.mpr inter_subset_right
  have eq (k : ℕ) : (roll u k ∩ AC).card = (u \ B).card := by
    rw [remaining_eq (roll_sub h k)]
    have z := (split (roll_sub h k)).2
    rw [roll_B h,roll_size (Subset.trans inter_subset_left h),roll_size h] at z
    have := (split h).2
    omega
  by_cases e : (u ∩ B).card = 4
  · obtain ⟨k,_,r⟩ := many_shapes.1 _ sub e
    rw [← roll_B h] at r
    have b := cap_bound (roll_thin h t k) inter_subset_left (four_bounds _ r)
    rw [eq k] at b
    omega
  by_cases f : (u ∩ B).card = 5
  · obtain ⟨k,_,r⟩ := many_shapes.2.1 _ sub f
    rw [← roll_B h] at r
    have b := (card_le_card (only_allowed (roll_thin h t k) inter_subset_left)).trans
      (five_bounds.2.2.2 _ r)
    rw [eq k] at b
    omega
  obtain ⟨k,_,r⟩ := many_shapes.2.2 _ sub (by omega)
  rw [← roll_B h] at r
  have b := card_le_card (only_allowed (r:=AC) (roll_thin h t k)
    (Subset.trans r inter_subset_left))
  rw [eq k,six_bounds.1,card_empty] at b
  have m : (u ∩ B).card ≤ 7 := (card_le_card inter_subset_right).trans (by decide : B.card ≤ 7)
  omega

theorem build21_bound : G.b allV ≤ 7 := by
  apply b_le_iff.mpr
  intro u h t
  by_cases l : 4 ≤ (u ∩ B).card
  · rw [← (split h).2]
    exact (large_bound h t l).1
  by_cases r : (u ∩ B).card ≤ 1
  · exact small_b h t r
  by_cases i : isolatedRow (u ∩ B)
  · exact independent_middle h t (by omega) i
  exact few_with_edge h t (by omega) i

theorem build21_exact : G.b allV = 7 := le_antisymm build21_bound seven_witness

end A404254Lean.TwentyOne

namespace A404254Lean
open Finset TwentyOne

theorem upper_twenty_one : F 21 ≤ 7 :=
  F_upper (card_range 21) build21_free build21_bound

end A404254Lean
