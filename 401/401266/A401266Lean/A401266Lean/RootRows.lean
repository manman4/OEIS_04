import A401266Lean.RootCounts

/-! On the ten-point side both roots are used. On the eleven-point side a point of the unused square misses one root and every other point uses both. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o
include h hv hc

theorem root_misses (hx : x ∈ A) :
    (({a,b} : Points) ∩ missingPartners V H x).card =
      if x ∈ ({c,d} : Points) then 1 else 0 := by
  by_cases low : x ∈ deficient23 V H
  · rw [if_pos ((o.low_iff hx).mp low)]
    have eq : missingPartners V H x \ ({a,b} : Points) = A.erase x \ neighbors H V x := by
      ext z
      constructor
      · intro hz
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
        obtain ⟨ne,zq⟩ := mem_erase.mp (h.hole_support hv (o.inside hx) hm)
        have zc := mem_sdiff.mpr ⟨zq,hn⟩
        rw [o.frame.rest,← o.low_inside hx low] at zc
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,(mem_inter.mp zc).1⟩,(mem_sdiff.mp hm).2⟩
      · intro hz
        exact mem_sdiff.mpr ⟨sdiff_subset_sdiff (erase_subset_erase _ o.inside) (Subset.refl _) hz,
          o.root_away (mem_erase.mp (mem_sdiff.mp hz).1).2⟩
    have sum := card_sdiff_add_card_inter (missingPartners V H x) ({a,b} : Points)
    rw [eq,inter_comm] at sum
    have := o.degree_correction h hv hc hx
    have := h.low_degree hv hc low
    omega
  · rw [if_neg (mt (o.low_iff hx).mpr low)]
    have hf : x ∈ fullPoints V H := by by_contra hn; exact low (mem_sdiff.mpr ⟨o.inside hx,hn⟩)
    have le := card_le_card (show ({a,b} : Points) ∩ missingPartners V H x ⊆ missingPartners V H x
      from inter_subset_right)
    unfold missingPartners at *
    rw [h.unused_degree (o.inside hx),hv,(mem_filter.mp hf).2] at le
    omega

theorem root_rows (hx : x ∈ A) :
    let M := row H (base a b C) x
    let k := degree (restrict H A) x
    let δ := if x ∈ ({c,d} : Points) then 1 else 0
    (A.card = 10 → degree M a = 1 ∧ degree M b = 1 ∧ (row H C x).card = k) ∧
    (A.card = 11 → degree M a + degree M b + δ = 2 ∧ (row H C x).card + 1 = k + δ) := by
  have sum := o.incidence_count h hx
  have sp := o.split_row (x := x)
  dsimp only at sum ⊢
  rw [sum_insert (by simpa using o.frame.ne),sum_singleton,o.root_misses h hv hc hx] at sum
  rw [sum_insert (by simpa using o.frame.ne),sum_singleton,o.base_row h hv hc hx] at sp
  have nx : x ∉ base a b C := by rw [o.base_eq]; simp [hx]
  have bound (z : ℕ) : degree (row H (base a b C) x) z ≤ 1 := by
    rw [(h.row_pairs nx).degree_at]; split <;> omega
  have := bound a
  have := bound b
  constructor
  · intro size
    have low : x ∉ ({c,d} : Points) := by
      apply mt (o.low_iff hx).mpr
      rcases o with s|s
      · have := s.cx; omega
      · exact fun e => (mem_sdiff.mp e).2 (s.right_full hx)
    rw [if_neg low] at sum
    omega
  · intro size
    omega

end Oriented

end A401266Lean
