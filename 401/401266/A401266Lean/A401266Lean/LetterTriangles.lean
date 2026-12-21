import A401266Lean.LetterRules

/-! The four shapes containing a triangle. In each one vertex 3 has no outgoing arrow. -/

namespace A401266Lean.FourLetters
open Finset

variable {w : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
theorem triangle_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he12 : w (edge 1 2) = 1) (le12 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2) :
    vertices w + 3 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv1_v2_e12
  have := h.one 3
  have := h.be01_e02_a30
  have := h.be01_e12_a31
  have := h.be02_e12_a32
  omega

set_option maxHeartbeats 2000000 in
theorem pendant_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he12 : w (edge 1 2) = 1) (le12 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he03 : w (edge 0 3) = 1) (le03 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 4 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv1_v2_e12
  have := h.one 3
  have := h.be01_e02_a30
  have := h.be01_e12_a31
  have := h.be02_e12_a32
  have := h.bv0_v3_e03
  have := h.be02_e03_a10
  have := h.be01_e03_a20
  have := h.bv3_e02_a13
  have := h.bv3_e01_a23
  have := h.bv1_e03_a21
  have := h.bv2_e03_a12
  by_cases hp : w 0 + w 1 + w 2 + w 3 ≤ 1
  · omega
  by_cases h1 : w 1 = 0 <;> omega

set_option maxHeartbeats 2000000 in
theorem diamond_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he12 : w (edge 1 2) = 1) (le12 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he03 : w (edge 0 3) = 1) (le03 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2)
    (he13 : w (edge 1 3) = 1) (le13 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 5 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv1_v2_e12
  have := h.one 3
  have := h.be01_e02_a30
  have := h.be01_e12_a31
  have := h.be02_e12_a32
  have := h.bv0_v3_e03
  have := h.be02_e03_a10
  have := h.be01_e03_a20
  have := h.bv3_e02_a13
  have := h.bv3_e01_a23
  have := h.bv1_e03_a21
  have := h.bv2_e03_a12
  have := h.bv1_v3_e13
  have := h.be12_e13_a01
  have := h.be01_e13_a21
  have := h.be03_e13_a23
  have := h.bv2_e13_a02
  have := h.bv3_e12_a03
  by_cases hp : w 0 + w 1 + w 2 + w 3 ≤ 1 <;> omega

set_option maxHeartbeats 2000000 in
theorem completeGraph_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he12 : w (edge 1 2) = 1) (le12 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2)
    (he03 : w (edge 0 3) = 1) (le03 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2)
    (he13 : w (edge 1 3) = 1) (le13 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2)
    (he23 : w (edge 2 3) = 1) (le23 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 6 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.bv1_v2_e12
  have := h.one 3
  have := h.be01_e02_a30
  have := h.be01_e12_a31
  have := h.be02_e12_a32
  have := h.bv0_v3_e03
  have := h.bv1_v3_e13
  have := h.bv2_v3_e23
  have := h.be02_e03_a10
  have := h.be01_e03_a20
  have := h.be12_e13_a01
  have := h.be01_e13_a21
  have := h.be03_e13_a23
  have := h.be12_e23_a02
  have := h.be02_e23_a12
  have := h.be13_e23_a03
  have := h.be03_e23_a13
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;> omega

end A401266Lean.FourLetters
