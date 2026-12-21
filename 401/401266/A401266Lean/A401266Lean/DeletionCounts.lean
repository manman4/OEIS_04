import A401266Lean.SmallCounts

/-! Lower bounds on block counts for orders twelve, eight and nine.
At equality in the deletion estimate all point degrees are forced. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem twelve_deletion (hv : V.card = 12) (ha : alpha V H ≤ 7) :
    ∀ x ∈ V, 6 ≤ (restrict H (V.erase x)).card := by
  intro x hx
  exact (h.restrictTo _).eleven_count (by rw [card_erase_of_mem hx,hv])
    ((alpha_restrict_le (erase_subset _ _)).trans ha)

theorem twelve_count (hv : V.card = 12) (ha : alpha V H ≤ 7) : 9 ≤ H.card := by
  have lower := h.twelve_deletion hv ha
  have cnt := h.lift_lower lower
  rw [hv] at cnt
  by_contra! hn
  have hc : H.card = 8 := by omega
  have cap : ∀ x ∈ V, degree H x ≤ 2 := by
    intro x hx
    have := lower x hx
    have := h.erase_count x
    omega
  have reg : ∀ x ∈ V, degree H x = 2 := by
    intro x hx
    by_contra hne
    have le := sum_lt_sum cap ⟨x,hx,by have := cap x hx; omega⟩
    rw [h.degree_sum,sum_const_nat (m:=2) (fun _ _ => rfl),hv,hc] at le
    omega
  have all : ∀ T ∈ H, Matching.deg (intersectionGraph V H) T = 3 := by
    intro T ht
    have hs : T ⊆ doubles V H := fun x hx =>
      mem_filter.mpr ⟨h.inside _ ht hx,reg x (h.inside _ ht hx)⟩
    rw [h.intersection_degree ht,inter_eq_left.mpr hs,h.triple _ ht]
  obtain ⟨C,he,hm⟩ := h.perfect_cover (Matching.eight graph_sub hc all)
  have := h.cover_lower hm
  omega

theorem eight_count (hv : V.card = 8) (ha : alpha V H ≤ 5) : 5 ≤ H.card := by
  by_contra! hc
  have eq : H.card = 4 := by
    by_contra hn
    have cap : ∀ x ∈ V, degree H x ≤ 1 := fun x hx => by
      have := h.cap_if_small hx
      omega
    have le := sum_le_sum cap
    rw [h.degree_sum,← card_eq_sum_ones] at le
    have := h.count_cover
    omega
  have hd : ∀ x ∈ V, degree H x ≤ 2 := fun x hx => by
    have := h.cap_if_small hx
    omega
  have := h.graph_lower hd
  obtain ⟨C,he,hm⟩ := h.perfect_cover (Matching.four graph_sub eq (by omega))
  have := h.cover_lower hm
  omega

theorem eight_cover (hv : V.card = 8) (hc : H.card ≤ 4) :
    ∃ C ⊆ V, C.card ≤ 2 ∧ Covers H C := by
  apply h.cover_of_alpha
  by_contra! hn
  have := h.eight_count hv (by omega)
  omega

theorem nine_count (hv : V.card = 9) (ha : alpha V H ≤ 5) : 8 ≤ H.card := by
  have cnt := h.lift_lower (b:=5) (fun x hx =>
    (h.restrictTo _).eight_count (by rw [card_erase_of_mem hx,hv])
      ((alpha_restrict_le (erase_subset _ _)).trans ha))
  rw [hv] at cnt
  omega

end System

end A401266Lean
