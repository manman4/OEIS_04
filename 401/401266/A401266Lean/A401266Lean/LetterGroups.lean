import A401266Lean.LetterTight
import A401266Lean.LetterRules

/-! Four fixed points and the groups from which at most one more point
may be chosen. The two spare edges in the fork case are counted separately. -/

namespace A401266Lean.FourLetters
open Finset

variable {w : ℕ → ℕ}

theorem fan_groups (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 0 2) = 1) (h3 : w (arr 0 3) = 1) :
    w 0 ≤ 1 ∧
    w (arr 2 0) + w (arr 3 2) + w (edge 0 3) ≤ 1 ∧
    w (arr 2 3) + w (arr 3 0) + w (edge 0 2) ≤ 1 ∧
    w (arr 2 1) + w (arr 3 1) ≤ 1 ∧
    w (edge 1 2) + w (edge 1 3) + w (edge 2 3) ≤ 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h.one 0
    omega
  · have := h.ba03_a20_a32
    have := h.be01_e03_a20
    have := h.be03_a01_a32
    omega
  · have := h.ba02_a23_a30
    have := h.be02_a01_a23
    have := h.be01_e02_a30
    omega
  · have := h.ba01_a21_a31
    omega
  · have := h.be12_e13_a01
    have := h.be12_e23_a02
    have := h.be13_e23_a03
    omega

theorem fork_groups (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 0 2) = 1) (h3 : w (arr 1 2) = 1) :
    w 0 + w 1 ≤ 1 ∧
    w 2 + w (edge 0 3) ≤ 1 ∧
    w (arr 2 1) + w (arr 3 1) + w (edge 1 2) ≤ 1 ∧
    w (arr 2 3) + w (arr 3 0) + w (edge 0 2) ≤ 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · have := h.bv0_v1_e01
    omega
  · have := h.bv2_e03_a12
    omega
  · have := h.ba01_a21_a31
    have := h.be12_a12_a21
    have := h.be01_e12_a31
    omega
  · have := h.ba02_a23_a30
    have := h.be02_a01_a23
    have := h.be01_e02_a30
    omega

theorem splitFan_groups (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 1 2) = 1) (h3 : w (arr 1 3) = 1) :
    w 1 + w (edge 2 3) ≤ 1 ∧
    w 2 + w (arr 3 2) + w (edge 0 3) ≤ 1 ∧
    w 3 + w (arr 2 3) + w (edge 0 2) ≤ 1 ∧
    w (arr 2 1) + w (arr 3 1) + w (edge 1 2) + w (edge 1 3) ≤ 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · have := h.bv1_e23_a01
    omega
  · have := h.bv2_e01_a32
    have := h.bv2_e03_a12
    have := h.be03_a01_a32
    omega
  · have := h.bv3_e01_a23
    have := h.bv3_e02_a13
    have := h.be02_a01_a23
    omega
  · have := h.ba01_a21_a31
    have := h.be12_a12_a21
    have := h.be01_e12_a31
    have := h.be01_e13_a21
    have := h.be13_a13_a31
    have := h.be12_e13_a01
    omega

set_option maxHeartbeats 1500000 in
theorem fan_bound (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 0 2) = 1) (h3 : w (arr 0 3) = 1) :
    vertices w + edges w + arrows w ≤ 8 := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := fan_groups h h0 h1 h2 h3
  have := h.bv1_a02_a03
  have := h.bv2_a01_a03
  have := h.bv3_a01_a02
  have := h.be01_a01_a10
  have := h.be01_a03_a12
  have := h.be01_a02_a13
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
  unfold vertices edges arrows
  by_cases h21 : w (arr 2 1) = 0 <;> omega

set_option maxHeartbeats 1500000 in
theorem fork_bound (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 0 2) = 1) (h3 : w (arr 1 2) = 1) :
    vertices w + edges w + arrows w ≤ 8 := by
  obtain ⟨g0,g1,g2,g3⟩ := fork_groups h h0 h1 h2 h3
  have := h.bv3_a01_a02
  have := h.be01_a03_a12
  have := h.be01_a01_a10
  have := h.be01_a02_a13
  have := h.ba01_a12_a20
  have := h.ba02_a12_a32
  have := h.one (edge 1 3)
  have := h.one (edge 2 3)
  have := h.bv2_e13_a02
  have := h.be01_e13_a21
  have := h.be12_e13_a01
  have := h.be13_a12_a30
  have := h.be03_a02_a31
  have := h.be02_e23_a12
  have := h.ba12_a23_a31
  have := h.be03_e13_a23
  have := h.bv1_e23_a01
  have := h.be12_e23_a02
  have := h.bv0_a21_a23
  have := h.be23_a21_a30
  have := h.bv2_a30_a31
  unfold vertices edges arrows
  by_cases h13 : w (edge 1 3) = 0 <;> by_cases h21 : w (arr 2 1) = 0 <;> omega

set_option maxHeartbeats 1500000 in
theorem splitFan_bound (h : Laws w)
    (h0 : w (edge 0 1) = 1) (h1 : w (arr 0 1) = 1) (h2 : w (arr 1 2) = 1) (h3 : w (arr 1 3) = 1) :
    vertices w + edges w + arrows w ≤ 8 := by
  obtain ⟨g0,g1,g2,g3⟩ := splitFan_groups h h0 h1 h2 h3
  have := h.bv0_a12_a13
  have := h.be01_a02_a13
  have := h.be01_a03_a12
  have := h.be01_a01_a10
  have := h.ba01_a12_a20
  have := h.ba01_a13_a30
  unfold vertices edges arrows
  omega

theorem tight_bound {S : Points} (hs : S ⊆ V) (hf : Free blocks S)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j)
    (he : edge i j ∈ S) (hr : r S i + r S j = 3) : S.card ≤ 8 := by
  obtain ⟨U,hu,hfu,hc,hb⟩ := normalize_tight hs hf hi hj hn he hr
  rw [← hc,weight_eq hu]
  have pick : ∀ x ∈ U, mark U x = 1 := fun x hx => if_pos hx
  rcases hb with h | h | h
  · apply fan_bound (laws hfu) <;> apply pick <;> apply h <;> decide
  · apply fork_bound (laws hfu) <;> apply pick <;> apply h <;> decide
  · apply splitFan_bound (laws hfu) <;> apply pick <;> apply h <;> decide

end A401266Lean.FourLetters
