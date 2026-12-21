import A401266Lean.LetterRules
import A401266Lean.LetterShapes

/-! The arrow bounds after normalizing the chosen vertices to an initial segment.
They apply whether or not any edges are present. -/

namespace A401266Lean.FourLetters
open Finset

variable {w : ℕ → ℕ}

theorem arrows0 (h : Laws w) :
    arrows w ≤ 8 := by
  unfold arrows
  have := h.ba10_a20_a30
  have := h.ba01_a21_a31
  have := h.ba02_a12_a32
  have := h.ba03_a13_a23
  omega

theorem arrows1 (h : Laws w) (p0 : w 0 = 1) :
    arrows w ≤ 7 := by
  unfold arrows
  have := h.ba10_a20_a30
  have := h.ba01_a21_a31
  have := h.ba02_a12_a32
  have := h.ba03_a13_a23
  have := h.bv0_a12_a13
  have := h.bv0_a21_a23
  have := h.bv0_a31_a32
  have := h.one (arr 0 1)
  have := h.one (arr 0 2)
  have := h.one (arr 0 3)
  have := h.ba12_a23_a31
  have := h.ba13_a21_a32
  by_cases h12 : w (arr 1 2) = 0 <;> omega

set_option maxHeartbeats 2000000 in
theorem arrows2 (h : Laws w) (p0 : w 0 = 1) (p1 : w 1 = 1) :
    arrows w ≤ 6 := by
  unfold arrows
  have := h.ba10_a20_a30
  have := h.ba01_a21_a31
  have := h.ba02_a12_a32
  have := h.ba03_a13_a23
  have := h.bv0_a12_a13
  have := h.bv0_a21_a23
  have := h.bv0_a31_a32
  have := h.bv1_a02_a03
  have := h.bv1_a20_a23
  have := h.bv1_a30_a32
  have := h.one (arr 0 1)
  have := h.one (arr 1 0)
  have := h.one (arr 2 0)
  have := h.one (arr 2 1)
  have := h.one (arr 3 0)
  have := h.one (arr 3 1)
  have := h.ba03_a20_a32
  have := h.ba13_a21_a32
  have := h.ba02_a23_a30
  have := h.ba12_a23_a31
  by_cases h23 : w (arr 2 3) = 0 <;> by_cases h32 : w (arr 3 2) = 0 <;> omega

set_option maxHeartbeats 2000000 in
theorem arrows3 (h : Laws w) (p0 : w 0 = 1) (p1 : w 1 = 1) (p2 : w 2 = 1) :
    arrows w ≤ 5 := by
  unfold arrows
  have := h.bv0_a12_a13
  have := h.bv0_a21_a23
  have := h.bv0_a31_a32
  have := h.bv1_a02_a03
  have := h.bv1_a20_a23
  have := h.bv1_a30_a32
  have := h.bv2_a01_a03
  have := h.bv2_a10_a13
  have := h.bv2_a30_a31
  have := h.one (arr 0 1)
  have := h.one (arr 0 2)
  have := h.one (arr 1 0)
  have := h.one (arr 1 2)
  have := h.one (arr 2 0)
  have := h.one (arr 2 1)
  have := h.ba01_a12_a20
  have := h.ba02_a10_a21
  have := h.ba02_a12_a32
  have := h.ba02_a23_a30
  have := h.ba12_a23_a31
  have := h.ba01_a13_a30
  have := h.ba03_a10_a31
  have := h.ba01_a21_a31
  have := h.ba03_a20_a32
  have := h.ba13_a21_a32
  have := h.ba10_a20_a30
  by_cases h0 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) ≤ 1 <;> by_cases h1 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 1 <;>
    by_cases h2 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 1 <;> omega

theorem arrows4 (h : Laws w) (p0 : w 0 = 1) (p1 : w 1 = 1) (p2 : w 2 = 1) (p3 : w 3 = 1) :
    arrows w ≤ 4 := by
  unfold arrows
  have := h.bv0_a12_a13
  have := h.bv0_a21_a23
  have := h.bv0_a31_a32
  have := h.bv1_a02_a03
  have := h.bv1_a20_a23
  have := h.bv1_a30_a32
  have := h.bv2_a01_a03
  have := h.bv2_a10_a13
  have := h.bv2_a30_a31
  have := h.bv3_a01_a02
  have := h.bv3_a10_a12
  have := h.bv3_a20_a21
  have d0 : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) ≤ 1 := by omega
  have d1 : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 1 := by omega
  have d2 : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 1 := by omega
  have d3 : (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 1 := by omega
  omega

theorem vertex_cover : ∀ P ∈ I.powerset, ∃ q ∈ orders,
    I.image (act q) = I ∧ P.image (act q) = range P.card := by decide +kernel

end A401266Lean.FourLetters
