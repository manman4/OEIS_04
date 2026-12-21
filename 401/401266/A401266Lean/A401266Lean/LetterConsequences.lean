import A401266Lean.LetterGroups
import A401266Lean.LetterArrows

/-! Intermediate obstructions in the fan and single-vertex cases. -/

namespace A401266Lean.FourLetters

variable {w : ℕ → ℕ}

/-- Taking a point from each of the first four groups of the fan
leaves no available edge in the last group. Both orientations are included. -/
theorem fan_last_empty (h : Laws w)
    (h0 : w (edge 0 1) = 1) (_h1 : w (arr 0 1) = 1)
    (h2 : w (arr 0 2) = 1) (h3 : w (arr 0 3) = 1)
    (p : w 0 = 1)
    (q : w (arr 2 0) + w (arr 3 2) + w (edge 0 3) = 1)
    (r : w (arr 2 3) + w (arr 3 0) + w (edge 0 2) = 1)
    (s : w (arr 2 1) + w (arr 3 1) = 1) :
    w (edge 1 2) + w (edge 1 3) + w (edge 2 3) = 0 := by
  have := h.bv0_a21_a23
  have := h.be02_a03_a21
  have := h.bv0_e12_a30
  have := h.be01_e13_a21
  have := h.be23_a21_a30
  have := h.bv0_a31_a32
  have := h.be03_a02_a31
  have := h.bv0_e13_a20
  have := h.be01_e12_a31
  have := h.be23_a20_a31
  by_cases h21 : w (arr 2 1) = 0 <;> omega

/-- Before imposing the directed triangle exclusions, the degree constraints
alone force one of the two directed triangles on the remaining three vertices. -/
theorem eight_forces_cycle
    (h0 : w (arr 1 0) + w (arr 2 0) + w (arr 3 0) ≤ 2)
    (h1 : w (arr 0 1) + w (arr 2 1) + w (arr 3 1) ≤ 2)
    (h2 : w (arr 0 2) + w (arr 1 2) + w (arr 3 2) ≤ 2)
    (h3 : w (arr 0 3) + w (arr 1 3) + w (arr 2 3) ≤ 2)
    (s1 : w (arr 1 2) + w (arr 1 3) ≤ 1)
    (s2 : w (arr 2 1) + w (arr 2 3) ≤ 1)
    (s3 : w (arr 3 1) + w (arr 3 2) ≤ 1)
    (o1 : w (arr 0 1) ≤ 1) (o2 : w (arr 0 2) ≤ 1) (o3 : w (arr 0 3) ≤ 1)
    (he : 8 ≤ arrows w) :
    w (arr 1 2) + w (arr 2 3) + w (arr 3 1) = 3 ∨
    w (arr 1 3) + w (arr 2 1) + w (arr 3 2) = 3 := by
  unfold arrows at he
  by_cases h12 : w (arr 1 2) = 0 <;> omega

theorem single_vertex_obstruction (h : Laws w) (p : w 0 = 1) : arrows w ≤ 7 := by
  by_contra! he
  have h1 := h.bv0_a12_a13
  have h2 := h.bv0_a21_a23
  have h3 := h.bv0_a31_a32
  have := eight_forces_cycle h.ba10_a20_a30 h.ba01_a21_a31 h.ba02_a12_a32
    h.ba03_a13_a23 (by omega) (by omega) (by omega)
    (h.one _) (h.one _) (h.one _) he
  have := h.ba12_a23_a31
  have := h.ba13_a21_a32
  omega

end A401266Lean.FourLetters
