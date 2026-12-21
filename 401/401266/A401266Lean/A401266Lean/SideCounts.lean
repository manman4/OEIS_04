import A401266Lean.SixCapacity
import A401266Lean.ElevenBound

/-! Side counts for a split with eighteen internal blocks. The ten-point lower bound on independence follows by summing all deletions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {X Y p : Points}

theorem side_counts (h : System V H) (cx : X.card = 11) (cy : Y.card = 10)
    (ax : alpha X (restrict H X) ≤ 6) (ay : alpha Y (restrict H Y) ≤ 6)
    (sum : (restrict H X).card + (restrict H Y).card = 18) :
    9 ≤ (restrict H X).card ∧ 6 ≤ (restrict H Y).card ∧
    alpha X (restrict H X) = 6 ∧ alpha Y (restrict H Y) = 6 := by
  have g := h.restrictTo X
  have k := h.restrictTo Y
  have lx := g.eleven_count_six cx ax
  have ly := k.ten_count_six cy ay
  have low := f_le_alpha g
  rw [cx] at low
  have := six_le_f_eleven
  refine ⟨lx,ly,by omega,?_⟩
  by_contra hn
  have b (x : ℕ) (hx : x ∈ Y) : 8 ≤ (restrict (restrict H Y) (Y.erase x)).card := by
    apply (k.restrictTo _).nine_count
    · rw [card_erase_of_mem hx,cy]
    · exact (alpha_restrict_le (erase_subset _ _)).trans (by omega)
  have le := k.lift_lower b
  rw [cy] at le
  omega

theorem System.three_splits (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (b17 : Min17 V H) (b15 : Min15 V H) (hp : p ∈ unused H V)
    (xs : X ⊆ V) (inc : X ∩ deficient23 V H ⊆ p)
    (cx : X.card = 11) (cy : Y.card = 10)
    (ax : alpha X (restrict H X) ≤ 6) (ay : alpha Y (restrict H Y) ≤ 6)
    (sum : (restrict H X).card + (restrict H Y).card = 18) :
    let u := (restrict H X).card
    let v := (restrict H Y).card
    (u = 12 ∧ v = 6) ∨ (u = 10 ∧ v = 8) ∨ (u = 11 ∧ v = 7) := by
  obtain ⟨lx,ly,_⟩ := side_counts h cx cy ax ay sum
  suffices (restrict H X).card ≠ 9 by dsimp only; omega
  intro e
  obtain ⟨Z,_,sz,ec⟩ := (h.restrictTo X).eleven_isolated_six cx ax e
  rw [restrict_again H (sdiff_subset : X \ Z ⊆ X)] at ec
  have sub : X \ Z ⊆ X := sdiff_subset
  have b := h.side_caps hv hc b17 b15 hp (sub.trans xs)
    ((inter_subset_inter sub (Subset.refl _)).trans inc) (Or.inr sz)
  omega

end A401266Lean
