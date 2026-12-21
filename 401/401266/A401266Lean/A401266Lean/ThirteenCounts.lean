import A401266Lean.IsolationCount

/-! Propagation to thirteen points. The isolation statement in order
twelve is kept as an explicit hypothesis. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def TwelveIsolation : Prop :=
  ∀ (V : Points) (H : Family), System V H → V.card = 12 → alpha V H ≤ 7 →
    H.card = 9 → ∃ T, Isolated H T

namespace System
variable (h : System V H)
include h

theorem thirteen_deletion (hv : V.card = 13) (ha : alpha V H ≤ 7) :
    ∀ x ∈ V, 9 ≤ (restrict H (V.erase x)).card := by
  intro x hx
  exact (h.restrictTo _).twelve_count (by rw [card_erase_of_mem hx,hv])
    ((alpha_restrict_le (erase_subset _ _)).trans ha)

theorem thirteen_cap (hv : V.card = 13) (ha : alpha V H ≤ 7) (hx : x ∈ V) :
    degree H x + 9 ≤ H.card := by
  have := h.thirteen_deletion hv ha x hx
  have := h.erase_count x
  omega

theorem thirteen_isolators (iso : TwelveIsolation) (hv : V.card = 13)
    (ha : alpha V H ≤ 7) (hc : 12 ≤ H.card) (hn : ∀ T ∈ H, ¬ Isolated H T) :
    3 * (V.filter (fun x => degree H x + 9 = H.card)).card ≤
      2 * (lowPoints V H).card := by
  apply h.isolation_count hn
  · intro x hx
    have := (mem_filter.mp hx).2
    omega
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    have := h.erase_count x
    obtain ⟨T,ht⟩ := iso _ _ (h.restrictTo (V.erase x))
      (by rw [card_erase_of_mem hx,hv]) ((alpha_restrict_le (erase_subset _ _)).trans ha)
      (by omega)
    exact ⟨T,mem_isolators.mpr ⟨hx,ht⟩⟩

theorem thirteen_count (iso : TwelveIsolation) (hv : V.card = 13)
    (ha : alpha V H ≤ 7) : 13 ≤ H.card := by
  have lower := h.lift_lower (h.thirteen_deletion hv ha)
  rw [hv] at lower
  by_contra! hn
  have hc : H.card = 12 := by omega
  have cap : ∀ x ∈ V, degree H x ≤ 3 := fun x hx => by
    have := h.thirteen_cap hv ha hx
    omega
  have no : ∀ T ∈ H, ¬ Isolated H T := by
    intro T ht hi
    have le : ∀ x ∈ V, degree H x + (if x ∈ T then 2 else 0) ≤ 3 := by
      intro x hx
      split
      · rename_i hm
        rw [hi.one hm]
      · exact cap _ hx
    have cnt := sum_le_sum le
    have eq : V.filter (fun x => x ∈ T) = T := by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp (fun hm => h.inside _ ht hm)
    rw [sum_add_distrib,h.degree_sum,← sum_filter,eq,
      sum_const_nat (m:=2) (fun _ _ => rfl),h.triple _ ht,
      sum_const_nat (m:=3) (fun _ _ => rfl),hv,hc] at cnt
    omega
  have many := h.thirteen_isolators iso hv ha hc.ge no
  have le : ∀ x ∈ V, degree H x ≤ 2 + if degree H x + 9 = H.card then 1 else 0 := by
    intro x hx
    have := cap x hx
    split <;> omega
  have cnt := sum_le_sum le
  rw [h.degree_sum,sum_add_distrib,sum_const_nat (m:=2) (fun _ _ => rfl),
    ← sum_filter,← card_eq_sum_ones,hv] at cnt
  have := card_le_card (show lowPoints V H ⊆ V from filter_subset _ _)
  omega

theorem thirteen_equality (iso : TwelveIsolation) (hv : V.card = 13)
    (ha : alpha V H ≤ 7) (hc : H.card = 13) :
    (∀ x ∈ V, degree H x = 3) ∨ ∃ T, Isolated H T := by
  by_cases hi : ∃ T, Isolated H T
  · exact Or.inr hi
  left
  have many := h.thirteen_isolators iso hv ha (by omega) (fun T _ ht => hi ⟨T,ht⟩)
  have le : ∀ x ∈ V, degree H x + (if degree H x ≤ 2 then 1 else 0) ≤
      3 + if degree H x + 9 = H.card then 1 else 0 := by
    intro x hx
    have := h.thirteen_cap hv ha hx
    split <;> split <;> omega
  have cnt := sum_le_sum le
  rw [sum_add_distrib,sum_add_distrib,h.degree_sum,
    sum_const_nat (m:=3) (fun _ _ => rfl),← sum_filter,← sum_filter,
    ← card_eq_sum_ones,← card_eq_sum_ones,hv] at cnt
  unfold lowPoints at many
  intro x hx
  have cap := h.thirteen_cap hv ha hx
  by_cases low : degree H x ≤ 2
  · have := card_pos.mpr (show (V.filter (fun y => degree H y ≤ 2)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,low⟩⟩)
    omega
  by_contra hn
  have := card_pos.mpr (show (V.filter (fun y => degree H y + 9 = H.card)).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩)
  omega

end System

end A401266Lean
