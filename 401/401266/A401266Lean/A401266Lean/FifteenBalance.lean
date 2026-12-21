import A401266Lean.FourCycleLeave

/-! For fifteen points, separate the missing pairs of the whole system from
those completed by a point in the eight-point complement. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include h hv hc

theorem degree_deficit (hs : T ⊆ V) :
    (∑ x ∈ T, degree H x) + (T ∩ deficient23 V H).card = T.card * 11 := by
  have eq (x : ℕ) (hx : x ∈ T) :
      degree H x + (if x ∈ deficient23 V H then 1 else 0) = 11 := by
    split
    · next hm => rw [(h.low_degree hv hc hm).1]
    · next hm =>
      have hf : x ∈ fullPoints V H := by by_contra hn; exact hm (mem_sdiff.mpr ⟨hs hx,hn⟩)
      exact (mem_filter.mp hf).2
  have he := sum_const_nat eq
  have hf : T.filter (fun x => x ∈ deficient23 V H) = T ∩ deficient23 V H := by
    ext; simp
  rw [sum_add_distrib,← sum_filter,← card_eq_sum_ones,hf] at he
  exact he

theorem fifteen_balance (hs : T ⊆ V) (ht : T.card = 15) :
    let S := V \ T
    (unused H T).card + (restrict H T).card * 3 + (∑ x ∈ S, (row H T x).card) = 105 ∧
    (restrict H T).card + (unused H S).card + (restrict H S).card =
      23 + (S ∩ deficient23 V H).card ∧
    (unused H T).card ≤ 4 ∧ (∀ x ∈ S, (row H T x).card ≤ 7) ∧
    15 ≤ (restrict H T).card := by
  have sz : (V \ T).card = 8 := by rw [card_sdiff_of_subset hs,hv,ht]
  have he := h.pair_partition T
  rw [ht,show Nat.choose 15 2 = 105 by decide] at he
  have eq := h.complement_count (V \ T)
  have sub : V \ (V \ T) = T := by ext; simp; grind
  rw [sub,hc,sz,show Nat.choose 8 2 = 28 by decide] at eq
  have hsum := h.degree_deficit hv hc (show V \ T ⊆ V from sdiff_subset)
  rw [sz] at hsum
  have hu : unused H T ⊆ unused H V := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨hp,hc⟩ := mem_powersetCard.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hp.trans hs,hc⟩,hn⟩
  have lim := (card_le_card hu).trans (h.four_holes hv hc).le
  have cap (x : ℕ) (hx : x ∈ V \ T) : (row H T x).card ≤ 7 := by
    have := h.row_size (mem_sdiff.mp hx).2
    omega
  have total := sum_le_sum cap
  rw [sum_const_nat (m := 7) (fun _ _ => rfl),sz] at total
  exact ⟨he,by omega,lim,cap,by omega⟩

end System

end A401266Lean
