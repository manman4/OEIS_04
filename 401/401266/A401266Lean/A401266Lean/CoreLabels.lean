import A401266Lean.CoreSizes

/-! Count labels on pairs outside the core. At a low point on the base side both of its missing partners lie in the core. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o

omit o in
theorem core_mem (hx : x ∈ C) : x ∈ coreSet a b C D :=
  mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx))

theorem low_core (hx : x ∈ C) (hl : x ∈ deficient23 V H) :
    deficient23 V H ⊆ coreSet a b C D := by
  have eq := o.flip.low_inside hx hl
  intro z hz
  by_cases hm : z ∈ ({a,b} : Points)
  · apply mem_union_left
    simp only [mem_insert,mem_singleton] at hm
    simp only [base,mem_insert]
    tauto
  have he := mem_sdiff.mpr ⟨hz,hm⟩
  rw [o.frame.rest,← eq] at he
  exact core_mem (mem_inter.mp he).1

include h hv hc

theorem label_count (sd : D ⊆ A) (hx : x ∈ C) :
    let T := coreSet a b C D
    (row H (A \ D) x).card + T.card =
      degree (restrict H T) x + 12 + (if x ∈ ({c,d} : Points) then 1 else 0) := by
  have sub := o.core_sub sd
  have xt : x ∈ coreSet a b C D := core_mem hx
  have sz := card_pos.mpr (show (coreSet a b C D).Nonempty from ⟨x,xt⟩)
  dsimp only
  by_cases hl : x ∈ deficient23 V H
  · have eq : (coreSet a b C D).erase x \ neighbors H V x = missingPartners V H x := by
      refine Subset.antisymm (sdiff_subset_sdiff (erase_subset_erase _ sub) (Subset.refl _)) ?_
      intro y hy
      obtain ⟨ne,yq⟩ := mem_erase.mp (h.hole_support hv (sub xt) hy)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,o.low_core hx hl yq⟩,(mem_sdiff.mp hy).2⟩
    have he := h.row_balance sub xt
    have low := h.low_degree hv hc hl
    rw [eq,low.1,low.2,o.outside] at he
    rw [if_pos ((o.flip.low_iff hx).mp hl)]
    omega
  · have hf : x ∈ fullPoints V H := by by_contra hn; exact hl (mem_sdiff.mpr ⟨sub xt,hn⟩)
    have he := h.full_row hv sub xt hf
    rw [o.outside] at he
    rw [if_neg (mt (o.flip.low_iff hx).mpr hl)]
    omega

theorem core_degree (hd : D ∈ restrict H A) (hx : x ∈ C) :
    let T := coreSet a b C D
    let k := degree (restrict H T) x
    3 ≤ k ∧ (T.card = 15 → x ∉ ({c,d} : Points) ∧ (row H (A \ D) x).card + 3 = k) ∧
    (T.card = 16 → k = 3 → x ∈ ({c,d} : Points)) := by
  have sz := (o.core_count h hv hc hd).1
  have eq := o.label_count h hv hc (mem_restrict.mp hd).2 hx
  have ten (small : C.card = 10) : x ∉ ({c,d} : Points) := by
    have hl : x ∉ deficient23 V H := by
      rcases o with s|s
      · exact fun e => (mem_sdiff.mp e).2 (s.right_full hx)
      · have := s.cx
        omega
    exact mt (o.flip.low_iff hx).mpr hl
  have := o.sizes
  dsimp only at eq ⊢
  split at eq <;> grind

end Oriented

end A401266Lean
