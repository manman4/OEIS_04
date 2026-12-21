import A401266Lean.MaskIndexing

/-! The seventeen-point pool can exceed a single word. Two distinct independent seven-sets can have the very same unused pairs, so a test involving a point label must retain point information. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IndexMasks

theorem pool_width (h : System V H) (hv : V.card = 17) (lo : 20 ≤ H.card) (hi : H.card ≤ 28) :
    52 ≤ (unused H V).card ∧ (unused H V).card ≤ 76 := by
  have count := h.pair_count
  rw [hv,show Nat.choose 17 2 = 136 by decide] at count
  omega

def wide : Family :=
  {{0,1,3},
    {1,2,4},
    {2,3,5},
    {3,4,6},
    {4,5,7},
    {5,6,8},
    {6,7,9},
    {7,8,10},
    {8,9,11},
    {9,10,12},
    {10,11,13},
    {11,12,14},
    {12,13,15},
    {13,14,16},
    {14,15,0},
    {15,16,1},
    {16,0,2},
    {0,4,9},
    {1,5,10},
    {2,6,11}}

def twins : Family :=
  {{6,0,8},{6,1,9},{6,2,10},{6,3,11},{6,4,12},{6,5,13},
   {7,0,9},{7,1,10},{7,2,11},{7,3,12},{7,4,13},{7,5,8}}

def valid (V : Points) (G : Family) :=
  (∀ t ∈ G, t ⊆ V ∧ t.card = 3) ∧
  (∀ t ∈ G, ∀ u ∈ G, t ≠ u → (t ∩ u).card ≤ 1)

theorem valid_system (g : valid V H) : System V H :=
  ⟨fun _ m => (g.1 _ m).1,fun _ m => (g.1 _ m).2,g.2⟩

set_option maxHeartbeats 1600000 in
theorem wide_example : System (range 17) wide ∧ wide.card = 20 ∧
    (unused wide (range 17)).card = 76 := by
  have g : valid (range 17) wide ∧ wide.card = 20 := by
    unfold valid
    decide +kernel
  have h := valid_system g.1
  have count := h.pair_count
  rw [card_range,g.2,show Nat.choose 17 2 = 136 by decide] at count
  exact ⟨h,g.2,by omega⟩

theorem lost_point : System (range 15) twins ∧
    ∃ A B : Points, A ⊆ range 15 ∧ B ⊆ range 15 ∧ A.card = 7 ∧ B.card = 7 ∧
      Free twins A ∧ Free twins B ∧ unused twins A = unused twins B ∧ 6 ∈ A ∧ 6 ∉ B := by
  refine ⟨valid_system ?_,insert 6 (range 6),insert 7 (range 6),?_⟩
  · unfold valid; decide +kernel
  · unfold Free; decide +kernel

end IndexMasks

end A401266Lean
