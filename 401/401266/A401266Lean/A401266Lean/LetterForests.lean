import A401266Lean.LetterRules

/-! Stars, paths and squares under the strict degree bounds. -/

namespace A401266Lean.FourLetters
open Finset

variable {w : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
theorem star_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he03 : w (edge 0 3) = 1) (le03 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 3 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv0_v3_e03
  have := h.be02_e03_a10
  have := h.be01_e03_a20
  have := h.be01_e02_a30
  by_cases hc : w 0 = 0
  · -- Each selected leaf excludes the two arrows into it from other leaves.
    have := h.bv1_e03_a21
    have := h.bv1_e02_a31
    have := h.bv2_e03_a12
    have := h.bv2_e01_a32
    have := h.bv3_e02_a13
    have := h.bv3_e01_a23
    have := h.ba12_a23_a31
    by_cases hz : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) = 0 <;>
      by_cases hp : w 1 + w 2 + w 3 = 0 <;> omega
  · -- With the center selected, each leaf emits at most one arrow.
    have := h.bv0_a12_a13
    have := h.bv0_a21_a23
    have := h.bv0_a31_a32
    by_cases hz : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) ≤ 1 <;> omega

set_option maxHeartbeats 2000000 in
theorem path_bound (h : Laws w)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he13 : w (edge 1 3) = 1) (le13 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 3 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v2_e02
  have := h.bv0_v1_e01
  have := h.bv1_v3_e13
  have := h.be01_e13_a21
  have := h.be01_e02_a30
  by_cases hp : w 0 + w 1 + w 2 + w 3 ≤ 1
  · omega
  have := h.bv0_e13_a20
  have := h.bv3_e01_a23
  have := h.bv3_e02_a13
  have := h.bv0_a31_a32
  have := h.bv1_e02_a31
  have := h.bv2_e01_a32
  have := h.bv2_e13_a02
  have := h.bv1_a20_a23
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · -- Both ends of the path are selected.
      have := h.bv2_a01_a03
      have := h.bv3_a10_a12
      have := h.one (arr 2 0)
      have := h.one (arr 3 1)
      have := h.be01_a01_a10
      have := h.be01_a03_a12
      have := h.ba01_a12_a20
      have := h.ba03_a10_a31
      by_cases h01 : w (arr 0 1) = 0 <;> omega
    · omega
  · omega

set_option maxHeartbeats 2000000 in
theorem square_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he13 : w (edge 1 3) = 1) (le13 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2)
    (he23 : w (edge 2 3) = 1) (le23 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 4 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv1_v3_e13
  have := h.bv2_v3_e23
  have := h.be01_e02_a30
  have := h.be13_e23_a03
  have := h.be02_e23_a12
  have := h.be01_e13_a21
  by_cases hp : w 0 + w 1 + w 2 + w 3 = 0
  · omega
  -- The selected vertices lie in one opposite pair. When one is
  -- selected, two disjoint forbidden pairs bound six outgoing slots.
  by_cases side : w 1 + w 2 = 0
  · have := h.bv0_e23_a10
    have := h.bv0_e13_a20
    have := h.bv0_a31_a32
    have := h.bv3_e02_a13
    have := h.bv3_e01_a23
    have := h.bv3_a01_a02
    have := h.be02_a01_a23
    have := h.be01_a02_a13
    have := h.be13_a10_a32
    have := h.be23_a20_a31
    by_cases h0 : w 0 = 0
    · omega
    · by_cases h3 : w 3 = 0 <;> omega
  · have := h.bv1_e23_a01
    have := h.bv1_e02_a31
    have := h.bv1_a20_a23
    have := h.bv2_e13_a02
    have := h.bv2_e01_a32
    have := h.bv2_a10_a13
    have := h.be02_a01_a23
    have := h.be01_a02_a13
    have := h.be13_a10_a32
    have := h.be23_a20_a31
    by_cases h1 : w 1 = 0
    · omega
    · by_cases h2 : w 2 = 0 <;> omega

end A401266Lean.FourLetters
