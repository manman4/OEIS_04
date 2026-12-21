import A401266Lean.OutsideCapacity
import A401266Lean.BlockCover

/-! Exclude 79 by summing the outside capacities and 80 by covering at most
one block on the full points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8) (hb : Min17 V H)
include h hv ha hb

theorem not79 (hc : H.card = 79) : False := by
  let P := fullPoints V H
  have sub : P ⊆ V := filter_subset _ _
  have low : 7 ≤ P.card := by have := h.full_count hv; unfold P; omega
  have hf : Free H P := h.free_full hv hb hc
  have hu : P.card ≤ 8 := (le_alpha sub hf).trans ha
  have em : restrict H P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t ht => hf _ (mem_restrict.mp ht).1 (mem_restrict.mp ht).2
  have he := h.pair_partition P
  rw [h.full_pairs hv (show P ⊆ fullPoints V H from Subset.rfl),em,card_empty] at he
  have needed : 21 ≤ P.card.choose 2 := by
    rcases (show P.card = 7 ∨ P.card = 8 by omega) with hh | hh <;> rw [hh] <;> decide
  have total := sum_sdiff sub (f := degree H)
  rw [full_sum (show P ⊆ fullPoints V H from Subset.rfl),h.degree_sum,hc] at total
  have bound (x : ℕ) (hx : x ∈ V \ P) :
      (row H P x).card + (degree H x + degree H x + degree H x) ≤ 31 := by
    have hh : (row H P x).card + 3 * degree H x ≤ 31 := h.outside_capacity hv hb hc ha hx
    omega
  have cap := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_nat (m := 31) (fun _ _ => rfl),card_sdiff_of_subset sub,hv] at cap
  have limit : ∑ x ∈ V \ P, (row H P x).card ≤ 19 := by omega
  omega

theorem not80 (hc : H.card = 80) : False := by
  let P := fullPoints V H
  have lo : 10 ≤ P.card := by have := h.full_count hv; unfold P; omega
  have small : (restrict H P).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,sp⟩ := mem_restrict.mp hp
    obtain ⟨hq,sq⟩ := mem_restrict.mp hq
    have sz := card_union_le p q
    rw [h.triple _ hp,h.triple _ hq] at sz
    have hl := h.full_six hv hb (union_subset sp sq) (le_trans (by decide : 6 ≤ 10) lo) sz
    exact card_le_one.mp (show (restrict H (p ∪ q)).card ≤ 1 by omega)
      p (mem_restrict.mpr ⟨hp,subset_union_left⟩) q (mem_restrict.mpr ⟨hq,subset_union_right⟩)
  have := (h.restrictTo P).count_cover
  have := (alpha_restrict_le (show P ⊆ V from filter_subset _ _)).trans ha
  omega

end System

end A401266Lean
