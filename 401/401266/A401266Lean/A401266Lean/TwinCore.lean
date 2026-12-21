import A401266Lean.TwinGroups

/-! The isolated block gives a 16-point core with 22 blocks. Every point in the core has degree at most five by deletion. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g

theorem sub : D ⊆ Y := (mem_restrict.mp g.iso.1).2
theorem block : D ∈ H := (mem_restrict.mp g.iso.1).1

include s
theorem core_sub : coreSet a b X D ⊆ V :=
  (show Oriented V H a b c d Y X from Or.inr s).core_sub g.sub

include h hv hc cx
theorem core_size :
    (coreSet a b X D).card = 16 ∧ (restrict H (coreSet a b X D)).card = 22 := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have eq := sum_const_nat (fun x hx => g.iso.one (x := x) hx)
  rw [h.triple _ g.block] at eq
  exact (o.core_table h hv hc g.iso.1).1 s.cy cx eq

theorem core_upper (b15 : Min15 V H) (hx : x ∈ coreSet a b X D) :
    degree (restrict H (coreSet a b X D)) x ≤ 5 := by
  obtain ⟨nt,mt⟩ := g.core_size s h hv hc cx
  have er := (h.restrictTo (coreSet a b X D)).erase_count x
  rw [restrict_again H (erase_subset _ _)] at er
  have low := b15 _ ((erase_subset x _).trans (g.core_sub s))
    (by rw [card_erase_of_mem hx,nt])
  omega

theorem outer_sizes :
    (row H (coreSet a b X D) z).card = 8 ∧
    ∀ w ∈ P ∪ Q, (row H (coreSet a b X D) w).card = 7 ∧
      (omitted H (coreSet a b X D) w).card = 2 := by
  have eq := (show Oriented V H a b c d Y X from Or.inr s).outside (D := D)
  have sz : (Y \ D).card = 7 := by rw [card_sdiff_of_subset g.sub,s.cy,h.triple _ g.block]
  have orient : Oriented V H a b c d Y X := Or.inr s
  have rev : V \ (Y \ D) = coreSet a b X D := by
    rw [← eq]
    have := g.core_sub s
    ext; simp; grind
  have sizes (v : ℕ) (hv' : v ∈ Y \ D) :
      (row H (coreSet a b X D) v).card = 5 + degree (restrict (restrict H Y) (Y \ D)) v := by
    have he := h.full_row hv (sdiff_subset.trans orient.inside) hv' (s.right_full (sdiff_subset hv'))
    rw [rev,sz] at he
    rw [restrict_again H sdiff_subset]
    omega
  refine ⟨by rw [sizes _ g.center,g.high],?_⟩
  intro w hw
  have hm := mem_erase.mp (g.union ▸ hw : w ∈ (Y \ D).erase z)
  have L := sizes w hm.2
  rw [g.low _ hw] at L
  have out : w ∈ V \ coreSet a b X D := by rw [eq]; exact hm.2
  have m := h.row_pairs (mem_sdiff.mp out).2
  refine ⟨L,?_⟩
  rw [omitted,card_sdiff_of_subset m.union_sub,m.union_card,L,(g.core_size s h hv hc cx).1]

end TwinGroups

end A401266Lean
