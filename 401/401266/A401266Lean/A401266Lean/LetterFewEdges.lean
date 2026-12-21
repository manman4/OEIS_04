import A401266Lean.LetterRules

/-! One or two chosen edges under the strict degree bounds. -/

namespace A401266Lean.FourLetters
open Finset

variable {w : ℕ → ℕ}

theorem disjoint_bounds (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he23 : w (edge 2 3) = 1) (le23 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w ≤ 2 ∧ arrows w ≤ 4 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv2_v3_e23
  constructor <;> omega

theorem matching_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he23 : w (edge 2 3) = 1) (le23 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2) :
    vertices w + 2 + arrows w ≤ 8 := by
  obtain ⟨hp,hd⟩ := disjoint_bounds h he01 le01 he23 le23
  omega

/-- The exceptional case where both other vertices emit three arrows. -/
theorem full_sources (h : Laws w) (h2 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) = 3)
    (h3 : (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) = 3) : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) = 0 := by
  have := h.one (arr 2 0)
  have := h.one (arr 2 1)
  have := h.one (arr 2 3)
  have := h.one (arr 3 0)
  have := h.one (arr 3 1)
  have := h.one (arr 3 2)
  have := h.ba10_a20_a30
  have := h.ba01_a21_a31
  have := h.ba02_a23_a30
  have := h.ba12_a23_a31
  have := h.ba03_a20_a32
  have := h.ba13_a21_a32
  omega

set_option maxHeartbeats 2000000 in
theorem single_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2) :
    vertices w + 1 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.one 2
  have := h.one 3
  have := h.one (arr 2 0)
  have := h.one (arr 2 1)
  have := h.one (arr 2 3)
  have := h.one (arr 3 0)
  have := h.one (arr 3 1)
  have := h.one (arr 3 2)
  have := h.bv0_a21_a23
  have := h.bv0_a31_a32
  have := h.bv1_a20_a23
  have := h.bv1_a30_a32
  have := h.bv2_a30_a31
  have := h.bv3_a20_a21
  have := h.bv2_e01_a32
  have := h.bv3_e01_a23
  by_cases h6 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) = 6
  · have := full_sources h (by omega) (by omega)
    omega
  · by_cases h2 : w 2 = 0 <;> by_cases h3 : w 3 = 0 <;> omega

set_option maxHeartbeats 2000000 in
theorem adjacent_bound (h : Laws w)
    (he01 : w (edge 0 1) = 1) (le01 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2)
    (he02 : w (edge 0 2) = 1) (le02 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2) :
    vertices w + 2 + arrows w ≤ 8 := by
  unfold vertices arrows
  have := h.bv0_v1_e01
  have := h.bv0_v2_e02
  have := h.one 3
  have := h.be01_e02_a30
  have := h.bv1_e02_a31
  have := h.bv2_e01_a32
  have := h.bv0_a31_a32
  have := h.one (arr 3 1)
  have := h.one (arr 3 2)
  have hrest : w 0 + w 1 + w 2 + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2 := by
    by_cases h0 : w 0 = 0 <;> omega
  by_cases h3 : w 3 = 0
  · omega
  have := h.bv3_e02_a13
  have := h.bv3_e01_a23
  have := h.bv3_a10_a12
  have := h.bv3_a20_a21
  by_cases h0 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) = 0 <;> omega

end A401266Lean.FourLetters
