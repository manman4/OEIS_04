import A401266Lean.LetterShapes
import A401266Lean.LetterIncidence

/-! The bounds for a disjoint pair of selected edges hold even if
additional edges are selected. -/

namespace A401266Lean.FourLetters
open Finset

theorem opposite_bounds {S : Points} (hf : Free blocks S) {i j k l : ℕ}
    (hq : (i,j,k,l) ∈ orders) (hij : edge i j ∈ S) (hkl : edge k l ∈ S)
    (h1 : r S i + r S j ≤ 2) (h2 : r S k + r S l ≤ 2) :
    (I ∩ S).card ≤ 2 ∧ (D ∩ S).card ≤ 4 := by
  have parts : ∀ q ∈ orders, let (a,b,c,d) := q;
      I = {a,b,c,d} ∧ a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ d ∈ I ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide +kernel
  obtain ⟨he,hi,hj,hk,hl,h01,h02,h03,h12,h13,h23⟩ := parts _ hq
  have atMost (a b : ℕ) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b)
      (hab : edge a b ∈ S) : mark S a + mark S b ≤ 1 := by
    have h := independent_vertices hf ha hb hne hab
    unfold mark
    split_ifs <;> grind only
  have u := atMost i j hi hj h01 hij
  have v := atMost k l hk hl h23 hkl
  rw [mark_sum, (degree_sums S).1,he]
  simp [h01,h02,h03,h12,h13,h23]
  omega

end A401266Lean.FourLetters
