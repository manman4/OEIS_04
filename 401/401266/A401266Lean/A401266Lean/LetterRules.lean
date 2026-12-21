import A401266Lean.LetterWeights

/-! Linear inequalities used below. A field name lists the three points
(v for vertex, e for edge and a for arrow). Each inequality is certified
against the block family, including both orientations of directed cycles. -/

namespace A401266Lean.FourLetters

structure Laws (w : ℕ → ℕ) : Prop where
  one : ∀ i, w i ≤ 1
  bv0_v1_e01 : w 0 + w 1 + w (edge 0 1) ≤ 2
  bv0_a12_a13 : w 0 + w (arr 1 2) + w (arr 1 3) ≤ 2
  bv1_e23_a01 : w 1 + w (edge 2 3) + w (arr 0 1) ≤ 2
  be12_e13_a01 : w (edge 1 2) + w (edge 1 3) + w (arr 0 1) ≤ 2
  be01_a01_a10 : w (edge 0 1) + w (arr 0 1) + w (arr 1 0) ≤ 2
  be01_a02_a13 : w (edge 0 1) + w (arr 0 2) + w (arr 1 3) ≤ 2
  ba01_a21_a31 : w (arr 0 1) + w (arr 2 1) + w (arr 3 1) ≤ 2
  ba01_a12_a20 : w (arr 0 1) + w (arr 1 2) + w (arr 2 0) ≤ 2
  be01_a03_a12 : w (edge 0 1) + w (arr 0 3) + w (arr 1 2) ≤ 2
  ba01_a13_a30 : w (arr 0 1) + w (arr 1 3) + w (arr 3 0) ≤ 2
  bv0_v2_e02 : w 0 + w 2 + w (edge 0 2) ≤ 2
  bv0_a21_a23 : w 0 + w (arr 2 1) + w (arr 2 3) ≤ 2
  bv2_e13_a02 : w 2 + w (edge 1 3) + w (arr 0 2) ≤ 2
  be12_e23_a02 : w (edge 1 2) + w (edge 2 3) + w (arr 0 2) ≤ 2
  be02_a02_a20 : w (edge 0 2) + w (arr 0 2) + w (arr 2 0) ≤ 2
  be02_a01_a23 : w (edge 0 2) + w (arr 0 1) + w (arr 2 3) ≤ 2
  ba02_a12_a32 : w (arr 0 2) + w (arr 1 2) + w (arr 3 2) ≤ 2
  ba02_a10_a21 : w (arr 0 2) + w (arr 1 0) + w (arr 2 1) ≤ 2
  be02_a03_a21 : w (edge 0 2) + w (arr 0 3) + w (arr 2 1) ≤ 2
  ba02_a23_a30 : w (arr 0 2) + w (arr 2 3) + w (arr 3 0) ≤ 2
  bv0_v3_e03 : w 0 + w 3 + w (edge 0 3) ≤ 2
  bv0_a31_a32 : w 0 + w (arr 3 1) + w (arr 3 2) ≤ 2
  bv3_e12_a03 : w 3 + w (edge 1 2) + w (arr 0 3) ≤ 2
  be13_e23_a03 : w (edge 1 3) + w (edge 2 3) + w (arr 0 3) ≤ 2
  be03_a03_a30 : w (edge 0 3) + w (arr 0 3) + w (arr 3 0) ≤ 2
  be03_a01_a32 : w (edge 0 3) + w (arr 0 1) + w (arr 3 2) ≤ 2
  ba03_a13_a23 : w (arr 0 3) + w (arr 1 3) + w (arr 2 3) ≤ 2
  ba03_a10_a31 : w (arr 0 3) + w (arr 1 0) + w (arr 3 1) ≤ 2
  be03_a02_a31 : w (edge 0 3) + w (arr 0 2) + w (arr 3 1) ≤ 2
  ba03_a20_a32 : w (arr 0 3) + w (arr 2 0) + w (arr 3 2) ≤ 2
  bv1_a02_a03 : w 1 + w (arr 0 2) + w (arr 0 3) ≤ 2
  bv0_e23_a10 : w 0 + w (edge 2 3) + w (arr 1 0) ≤ 2
  be02_e03_a10 : w (edge 0 2) + w (edge 0 3) + w (arr 1 0) ≤ 2
  ba10_a20_a30 : w (arr 1 0) + w (arr 2 0) + w (arr 3 0) ≤ 2
  bv1_v2_e12 : w 1 + w 2 + w (edge 1 2) ≤ 2
  bv1_a20_a23 : w 1 + w (arr 2 0) + w (arr 2 3) ≤ 2
  bv2_e03_a12 : w 2 + w (edge 0 3) + w (arr 1 2) ≤ 2
  be02_e23_a12 : w (edge 0 2) + w (edge 2 3) + w (arr 1 2) ≤ 2
  be12_a12_a21 : w (edge 1 2) + w (arr 1 2) + w (arr 2 1) ≤ 2
  be12_a10_a23 : w (edge 1 2) + w (arr 1 0) + w (arr 2 3) ≤ 2
  be12_a13_a20 : w (edge 1 2) + w (arr 1 3) + w (arr 2 0) ≤ 2
  ba12_a23_a31 : w (arr 1 2) + w (arr 2 3) + w (arr 3 1) ≤ 2
  bv1_v3_e13 : w 1 + w 3 + w (edge 1 3) ≤ 2
  bv1_a30_a32 : w 1 + w (arr 3 0) + w (arr 3 2) ≤ 2
  bv3_e02_a13 : w 3 + w (edge 0 2) + w (arr 1 3) ≤ 2
  be03_e23_a13 : w (edge 0 3) + w (edge 2 3) + w (arr 1 3) ≤ 2
  be13_a13_a31 : w (edge 1 3) + w (arr 1 3) + w (arr 3 1) ≤ 2
  be13_a10_a32 : w (edge 1 3) + w (arr 1 0) + w (arr 3 2) ≤ 2
  be13_a12_a30 : w (edge 1 3) + w (arr 1 2) + w (arr 3 0) ≤ 2
  ba13_a21_a32 : w (arr 1 3) + w (arr 2 1) + w (arr 3 2) ≤ 2
  bv2_a01_a03 : w 2 + w (arr 0 1) + w (arr 0 3) ≤ 2
  bv0_e13_a20 : w 0 + w (edge 1 3) + w (arr 2 0) ≤ 2
  be01_e03_a20 : w (edge 0 1) + w (edge 0 3) + w (arr 2 0) ≤ 2
  bv2_a10_a13 : w 2 + w (arr 1 0) + w (arr 1 3) ≤ 2
  bv1_e03_a21 : w 1 + w (edge 0 3) + w (arr 2 1) ≤ 2
  be01_e13_a21 : w (edge 0 1) + w (edge 1 3) + w (arr 2 1) ≤ 2
  bv2_v3_e23 : w 2 + w 3 + w (edge 2 3) ≤ 2
  bv2_a30_a31 : w 2 + w (arr 3 0) + w (arr 3 1) ≤ 2
  bv3_e01_a23 : w 3 + w (edge 0 1) + w (arr 2 3) ≤ 2
  be03_e13_a23 : w (edge 0 3) + w (edge 1 3) + w (arr 2 3) ≤ 2
  be23_a23_a32 : w (edge 2 3) + w (arr 2 3) + w (arr 3 2) ≤ 2
  be23_a20_a31 : w (edge 2 3) + w (arr 2 0) + w (arr 3 1) ≤ 2
  be23_a21_a30 : w (edge 2 3) + w (arr 2 1) + w (arr 3 0) ≤ 2
  bv3_a01_a02 : w 3 + w (arr 0 1) + w (arr 0 2) ≤ 2
  bv0_e12_a30 : w 0 + w (edge 1 2) + w (arr 3 0) ≤ 2
  be01_e02_a30 : w (edge 0 1) + w (edge 0 2) + w (arr 3 0) ≤ 2
  bv3_a10_a12 : w 3 + w (arr 1 0) + w (arr 1 2) ≤ 2
  bv1_e02_a31 : w 1 + w (edge 0 2) + w (arr 3 1) ≤ 2
  be01_e12_a31 : w (edge 0 1) + w (edge 1 2) + w (arr 3 1) ≤ 2
  bv3_a20_a21 : w 3 + w (arr 2 0) + w (arr 2 1) ≤ 2
  bv2_e01_a32 : w 2 + w (edge 0 1) + w (arr 3 2) ≤ 2
  be02_e12_a32 : w (edge 0 2) + w (edge 1 2) + w (arr 3 2) ≤ 2

private theorem from_rule {S : Points} (hf : Free blocks S) (x y z : ℕ)
    (r : ℕ) (q : Quad) (hr : r ∈ (Finset.range 9).erase 0) (hq : q ∈ orders)
    (he : ({x,y,z} : Points) = rule r q) : mark S x + mark S y + mark S z ≤ 2 := by
  apply mark_block hf
  exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨q,hq,he.symm⟩⟩

set_option maxHeartbeats 6000000 in
theorem laws {S : Points} (hf : Free blocks S) : Laws (mark S) where
  one := mark_one S
  bv0_v1_e01 := from_rule hf 0 1 (edge 0 1) 1 (1,0,3,2) (by decide) (by decide) (by decide)
  bv0_a12_a13 := from_rule hf 0 (arr 1 2) (arr 1 3) 2 (0,1,3,2) (by decide) (by decide) (by decide)
  bv1_e23_a01 := from_rule hf 1 (edge 2 3) (arr 0 1) 3 (0,1,3,2) (by decide) (by decide) (by decide)
  be12_e13_a01 := from_rule hf (edge 1 2) (edge 1 3) (arr 0 1) 4 (0,1,3,2) (by decide) (by decide) (by decide)
  be01_a01_a10 := from_rule hf (edge 0 1) (arr 0 1) (arr 1 0) 5 (1,0,3,2) (by decide) (by decide) (by decide)
  be01_a02_a13 := from_rule hf (edge 0 1) (arr 0 2) (arr 1 3) 6 (1,0,3,2) (by decide) (by decide) (by decide)
  ba01_a21_a31 := from_rule hf (arr 0 1) (arr 2 1) (arr 3 1) 7 (3,1,2,0) (by decide) (by decide) (by decide)
  ba01_a12_a20 := from_rule hf (arr 0 1) (arr 1 2) (arr 2 0) 8 (2,0,1,3) (by decide) (by decide) (by decide)
  be01_a03_a12 := from_rule hf (edge 0 1) (arr 0 3) (arr 1 2) 6 (1,0,2,3) (by decide) (by decide) (by decide)
  ba01_a13_a30 := from_rule hf (arr 0 1) (arr 1 3) (arr 3 0) 8 (3,0,1,2) (by decide) (by decide) (by decide)
  bv0_v2_e02 := from_rule hf 0 2 (edge 0 2) 1 (2,0,3,1) (by decide) (by decide) (by decide)
  bv0_a21_a23 := from_rule hf 0 (arr 2 1) (arr 2 3) 2 (0,2,3,1) (by decide) (by decide) (by decide)
  bv2_e13_a02 := from_rule hf 2 (edge 1 3) (arr 0 2) 3 (0,2,3,1) (by decide) (by decide) (by decide)
  be12_e23_a02 := from_rule hf (edge 1 2) (edge 2 3) (arr 0 2) 4 (0,2,3,1) (by decide) (by decide) (by decide)
  be02_a02_a20 := from_rule hf (edge 0 2) (arr 0 2) (arr 2 0) 5 (2,0,3,1) (by decide) (by decide) (by decide)
  be02_a01_a23 := from_rule hf (edge 0 2) (arr 0 1) (arr 2 3) 6 (2,0,3,1) (by decide) (by decide) (by decide)
  ba02_a12_a32 := from_rule hf (arr 0 2) (arr 1 2) (arr 3 2) 7 (3,2,1,0) (by decide) (by decide) (by decide)
  ba02_a10_a21 := from_rule hf (arr 0 2) (arr 1 0) (arr 2 1) 8 (2,1,0,3) (by decide) (by decide) (by decide)
  be02_a03_a21 := from_rule hf (edge 0 2) (arr 0 3) (arr 2 1) 6 (2,0,1,3) (by decide) (by decide) (by decide)
  ba02_a23_a30 := from_rule hf (arr 0 2) (arr 2 3) (arr 3 0) 8 (3,0,2,1) (by decide) (by decide) (by decide)
  bv0_v3_e03 := from_rule hf 0 3 (edge 0 3) 1 (3,0,2,1) (by decide) (by decide) (by decide)
  bv0_a31_a32 := from_rule hf 0 (arr 3 1) (arr 3 2) 2 (0,3,2,1) (by decide) (by decide) (by decide)
  bv3_e12_a03 := from_rule hf 3 (edge 1 2) (arr 0 3) 3 (0,3,2,1) (by decide) (by decide) (by decide)
  be13_e23_a03 := from_rule hf (edge 1 3) (edge 2 3) (arr 0 3) 4 (0,3,2,1) (by decide) (by decide) (by decide)
  be03_a03_a30 := from_rule hf (edge 0 3) (arr 0 3) (arr 3 0) 5 (3,0,2,1) (by decide) (by decide) (by decide)
  be03_a01_a32 := from_rule hf (edge 0 3) (arr 0 1) (arr 3 2) 6 (3,0,2,1) (by decide) (by decide) (by decide)
  ba03_a13_a23 := from_rule hf (arr 0 3) (arr 1 3) (arr 2 3) 7 (2,3,1,0) (by decide) (by decide) (by decide)
  ba03_a10_a31 := from_rule hf (arr 0 3) (arr 1 0) (arr 3 1) 8 (3,1,0,2) (by decide) (by decide) (by decide)
  be03_a02_a31 := from_rule hf (edge 0 3) (arr 0 2) (arr 3 1) 6 (3,0,1,2) (by decide) (by decide) (by decide)
  ba03_a20_a32 := from_rule hf (arr 0 3) (arr 2 0) (arr 3 2) 8 (3,2,0,1) (by decide) (by decide) (by decide)
  bv1_a02_a03 := from_rule hf 1 (arr 0 2) (arr 0 3) 2 (1,0,3,2) (by decide) (by decide) (by decide)
  bv0_e23_a10 := from_rule hf 0 (edge 2 3) (arr 1 0) 3 (1,0,3,2) (by decide) (by decide) (by decide)
  be02_e03_a10 := from_rule hf (edge 0 2) (edge 0 3) (arr 1 0) 4 (1,0,3,2) (by decide) (by decide) (by decide)
  ba10_a20_a30 := from_rule hf (arr 1 0) (arr 2 0) (arr 3 0) 7 (3,0,2,1) (by decide) (by decide) (by decide)
  bv1_v2_e12 := from_rule hf 1 2 (edge 1 2) 1 (2,1,3,0) (by decide) (by decide) (by decide)
  bv1_a20_a23 := from_rule hf 1 (arr 2 0) (arr 2 3) 2 (1,2,3,0) (by decide) (by decide) (by decide)
  bv2_e03_a12 := from_rule hf 2 (edge 0 3) (arr 1 2) 3 (1,2,3,0) (by decide) (by decide) (by decide)
  be02_e23_a12 := from_rule hf (edge 0 2) (edge 2 3) (arr 1 2) 4 (1,2,3,0) (by decide) (by decide) (by decide)
  be12_a12_a21 := from_rule hf (edge 1 2) (arr 1 2) (arr 2 1) 5 (2,1,3,0) (by decide) (by decide) (by decide)
  be12_a10_a23 := from_rule hf (edge 1 2) (arr 1 0) (arr 2 3) 6 (2,1,3,0) (by decide) (by decide) (by decide)
  be12_a13_a20 := from_rule hf (edge 1 2) (arr 1 3) (arr 2 0) 6 (2,1,0,3) (by decide) (by decide) (by decide)
  ba12_a23_a31 := from_rule hf (arr 1 2) (arr 2 3) (arr 3 1) 8 (3,1,2,0) (by decide) (by decide) (by decide)
  bv1_v3_e13 := from_rule hf 1 3 (edge 1 3) 1 (3,1,2,0) (by decide) (by decide) (by decide)
  bv1_a30_a32 := from_rule hf 1 (arr 3 0) (arr 3 2) 2 (1,3,2,0) (by decide) (by decide) (by decide)
  bv3_e02_a13 := from_rule hf 3 (edge 0 2) (arr 1 3) 3 (1,3,2,0) (by decide) (by decide) (by decide)
  be03_e23_a13 := from_rule hf (edge 0 3) (edge 2 3) (arr 1 3) 4 (1,3,2,0) (by decide) (by decide) (by decide)
  be13_a13_a31 := from_rule hf (edge 1 3) (arr 1 3) (arr 3 1) 5 (3,1,2,0) (by decide) (by decide) (by decide)
  be13_a10_a32 := from_rule hf (edge 1 3) (arr 1 0) (arr 3 2) 6 (3,1,2,0) (by decide) (by decide) (by decide)
  be13_a12_a30 := from_rule hf (edge 1 3) (arr 1 2) (arr 3 0) 6 (3,1,0,2) (by decide) (by decide) (by decide)
  ba13_a21_a32 := from_rule hf (arr 1 3) (arr 2 1) (arr 3 2) 8 (3,2,1,0) (by decide) (by decide) (by decide)
  bv2_a01_a03 := from_rule hf 2 (arr 0 1) (arr 0 3) 2 (2,0,3,1) (by decide) (by decide) (by decide)
  bv0_e13_a20 := from_rule hf 0 (edge 1 3) (arr 2 0) 3 (2,0,3,1) (by decide) (by decide) (by decide)
  be01_e03_a20 := from_rule hf (edge 0 1) (edge 0 3) (arr 2 0) 4 (2,0,3,1) (by decide) (by decide) (by decide)
  bv2_a10_a13 := from_rule hf 2 (arr 1 0) (arr 1 3) 2 (2,1,3,0) (by decide) (by decide) (by decide)
  bv1_e03_a21 := from_rule hf 1 (edge 0 3) (arr 2 1) 3 (2,1,3,0) (by decide) (by decide) (by decide)
  be01_e13_a21 := from_rule hf (edge 0 1) (edge 1 3) (arr 2 1) 4 (2,1,3,0) (by decide) (by decide) (by decide)
  bv2_v3_e23 := from_rule hf 2 3 (edge 2 3) 1 (3,2,1,0) (by decide) (by decide) (by decide)
  bv2_a30_a31 := from_rule hf 2 (arr 3 0) (arr 3 1) 2 (2,3,1,0) (by decide) (by decide) (by decide)
  bv3_e01_a23 := from_rule hf 3 (edge 0 1) (arr 2 3) 3 (2,3,1,0) (by decide) (by decide) (by decide)
  be03_e13_a23 := from_rule hf (edge 0 3) (edge 1 3) (arr 2 3) 4 (2,3,1,0) (by decide) (by decide) (by decide)
  be23_a23_a32 := from_rule hf (edge 2 3) (arr 2 3) (arr 3 2) 5 (3,2,1,0) (by decide) (by decide) (by decide)
  be23_a20_a31 := from_rule hf (edge 2 3) (arr 2 0) (arr 3 1) 6 (3,2,1,0) (by decide) (by decide) (by decide)
  be23_a21_a30 := from_rule hf (edge 2 3) (arr 2 1) (arr 3 0) 6 (3,2,0,1) (by decide) (by decide) (by decide)
  bv3_a01_a02 := from_rule hf 3 (arr 0 1) (arr 0 2) 2 (3,0,2,1) (by decide) (by decide) (by decide)
  bv0_e12_a30 := from_rule hf 0 (edge 1 2) (arr 3 0) 3 (3,0,2,1) (by decide) (by decide) (by decide)
  be01_e02_a30 := from_rule hf (edge 0 1) (edge 0 2) (arr 3 0) 4 (3,0,2,1) (by decide) (by decide) (by decide)
  bv3_a10_a12 := from_rule hf 3 (arr 1 0) (arr 1 2) 2 (3,1,2,0) (by decide) (by decide) (by decide)
  bv1_e02_a31 := from_rule hf 1 (edge 0 2) (arr 3 1) 3 (3,1,2,0) (by decide) (by decide) (by decide)
  be01_e12_a31 := from_rule hf (edge 0 1) (edge 1 2) (arr 3 1) 4 (3,1,2,0) (by decide) (by decide) (by decide)
  bv3_a20_a21 := from_rule hf 3 (arr 2 0) (arr 2 1) 2 (3,2,1,0) (by decide) (by decide) (by decide)
  bv2_e01_a32 := from_rule hf 2 (edge 0 1) (arr 3 2) 3 (3,2,1,0) (by decide) (by decide) (by decide)
  be02_e12_a32 := from_rule hf (edge 0 2) (edge 1 2) (arr 3 2) 4 (3,2,1,0) (by decide) (by decide) (by decide)

end A401266Lean.FourLetters
