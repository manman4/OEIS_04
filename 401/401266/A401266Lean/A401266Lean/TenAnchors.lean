import A401266Lean.SideLabels

/-! In the orientation with the second endpoint outside the added triple, each of the three rows uses the first root. Only the first endpoint of the opposite edge can miss the second root. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem anchor_profile (hx : x ∈ X) (nd : x ≠ d) :
    let M := row H (base a b Y) x
    let k := degree (restrict H X) x
    degree M a = 1 ∧ degree M b = (if x = c then 0 else 1) ∧
      (row H Y x).card + 1 = k + (if x = c then 1 else 0) := by
  have o : Oriented V H a b c d X Y := Or.inl s
  have nx : x ∉ base a b Y := by rw [o.base_eq]; simp [hx]
  have prof := (o.root_rows h hv hc hx).2 s.cx
  have bound (z : ℕ) : degree (row H (base a b Y) x) z ≤ 1 := by
    rw [(h.row_pairs nx).degree_at]; split <;> omega
  have := bound a
  have := bound b
  simp only [mem_insert,mem_singleton,nd,or_false] at prof
  by_cases eq : x = c
  · have gap : ({x,b} : Points) ∈ unused H V := by
      rw [eq,show ({c,b} : Points) = {b,c} from insert_comm _ _ ∅]; exact s.second
    have miss := unmatched gap (base a b Y)
    have zero := (h.row_pairs nx).degree_at b
    rw [if_neg miss] at zero
    rw [if_pos eq] at prof
    simp only [if_pos eq]; omega
  · rw [if_neg eq] at prof
    simp only [if_neg eq]; omega

theorem root_choice (hx : x ∈ X) (nd : x ≠ d) :
    ∃ l ∈ Y, ({a,l} : Points) ∈ row H (base a b Y) x :=
  (show Oriented V H a b c d X Y from Or.inl s).at_anchor (by simp) (s.anchor_profile h hv hc hx nd).1

omit hv hc in
theorem distinct_choices (hx : x ∈ X) (ne : x ≠ y) {l r : ℕ}
    (hl : ({a,l} : Points) ∈ row H (base a b Y) x)
    (hr : ({a,r} : Points) ∈ row H (base a b Y) y) : l ≠ r := by
  have o : Oriented V H a b c d X Y := Or.inl s
  have nx : x ∉ base a b Y := by rw [o.base_eq]; simp [hx]
  rintro rfl
  exact disjoint_left.mp (h.rows_disjoint nx ne) hl hr

end Sides

end A401266Lean
