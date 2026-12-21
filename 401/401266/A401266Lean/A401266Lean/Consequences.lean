import A401266Lean.TwentyThree
import A401266Lean.Rows
import A401266Lean.Bounds
import A401266Lean.Relabel

/-! Arithmetic specializations of degree counts and construction bounds. -/
namespace A401266Lean
open Finset

theorem System.eleven_unused {V : Points} {H : Family} (h : System V H)
    (hv : V.card = 11) :
    (unused H V).card % 3 = 1 ∧
    ∀ x ∈ V, (V.erase x \ neighbors H V x).card % 2 = 0 := by
  constructor
  · have hh := h.pair_count
    rw [hv, show Nat.choose 11 2 = 55 by decide] at hh
    omega
  · intro x hx
    rw [h.unused_degree hx,hv]
    omega

theorem interval_upper {n : ℕ} (hn : n ≤ 15) : f n ≤ 6 :=
  (f_mono hn).trans Rows.fifteen_upper

theorem ten_upper : f 10 ≤ 5 :=
  (f_step 9).trans (Nat.add_le_add_right Affine.nine_upper 1)

namespace Rows

/-- The four columns different from z are partitioned by two midpoint pairs. -/
theorem midpoint_pairs : ∀ z ∈ range 5,
    let a := (z+1)%5
    let b := (z+4)%5
    let c := (z+2)%5
    let d := (z+3)%5
    ({a,b,c,d} : Points).card = 4 ∧
    ∀ x ∈ range 5, ∀ y ∈ range 5, x ≠ y →
      (mid x y = z ↔ ({x,y} : Points) = {a,b} ∨ ({x,y} : Points) = {c,d}) := by
  decide +kernel

theorem normalize_pair : ∀ u ∈ range 5, ∀ v ∈ range 5, u ≠ v →
    ∃ a ∈ range 5, ∃ b ∈ range 5, a ≠ 0 ∧
      (a*u+b)%5 = 2 ∧ (a*v+b)%5 = 3 := by
  decide +kernel

theorem affine_midpoint : ∀ a ∈ range 5, a ≠ 0 → ∀ b ∈ range 5,
    ∀ x ∈ range 5, ∀ y ∈ range 5,
    ((a*x+b)%5 = (a*y+b)%5 ↔ x = y) ∧
      mid ((a*x+b)%5) ((a*y+b)%5) = (a*mid x y+b)%5 := by
  decide +kernel

end Rows

namespace Affine

/-- For each base-three digit the third point is the additive inverse
of the sum of the other two digits. -/
theorem negSum_iff {x y z : ℕ} (hz : z < 3) :
    negSum x y = z ↔ (x+y+z)%3 = 0 := by
  unfold negSum
  omega

theorem third_iff {x y z : ℕ} (hz : z < 27) :
    third x y = z ↔
      (x/9 + y/9 + z/9)%3 = 0 ∧ (x/3 + y/3 + (z/3)%3)%3 = 0 ∧
      (x+y+z%3)%3 = 0 := by
  rw [← negSum_iff (show z/9 < 3 by omega), ← negSum_iff (show (z/3)%3 < 3 by omega),
    ← negSum_iff (show z%3 < 3 by omega)]
  have b (u v : ℕ) : negSum u v < 3 := Nat.mod_lt _ (by decide)
  have := b (x/9) (y/9)
  have := b (x/3) (y/3)
  have := b x y
  unfold third
  omega

theorem line_iff {x y z : ℕ} (hx : x ∈ range 27) (hy : y ∈ range 27) (hne : x ≠ y) :
    ({x,y,z} : Points) ∈ lines ↔ third x y = z := by
  constructor
  · intro ht
    have he := (mem_filter.mp ht).2 x (by simp) y (by simp) hne
    have hl := coordinate_laws x hx y hy hne
    simp only [mem_insert, mem_singleton] at he
    exact (he.resolve_left (Ne.symm hl.2.1)).resolve_left (Ne.symm hl.2.2.1)
  · rintro rfl
    exact line_mem hx hy hne

end Affine
end A401266Lean
