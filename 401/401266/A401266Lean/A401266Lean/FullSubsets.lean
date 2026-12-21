import A401266Lean.SeventeenReduction

/-! Bounds for induced blocks on small subsets of the full-degree points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {S : Points}
theorem restrict_mono (H : Family) (hs : T ⊆ U) : restrict H T ⊆ restrict H U :=
  fun _ ht => mem_restrict.mpr ⟨(mem_restrict.mp ht).1,(mem_restrict.mp ht).2.trans hs⟩

theorem full_sub (hs : S ⊆ fullPoints V H) : S ⊆ V :=
  hs.trans (filter_subset _ _)

theorem full_sum (hs : S ⊆ fullPoints V H) : ∑ x ∈ S, degree H x = S.card * 11 :=
  sum_const_nat fun _ hx => (mem_filter.mp (hs hx)).2

namespace System
variable (h : System V H) (hv : V.card = 23)
include h hv

theorem full_pairs (hs : S ⊆ fullPoints V H) : unused H S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hc
  obtain ⟨t,ht',ha,hb⟩ := h.full_used hv (hs (ht (mem_insert_self _ _)))
    (full_sub hs (ht (by simp : b ∈ ({a,b} : Points)))) ne.symm
  exact hn t ht' (insert_subset ha (singleton_subset_iff.mpr hb))

theorem six_bound (hb : Min17 V H) (hs : S ⊆ V) (hc : S.card = 6) :
    (∑ x ∈ S, degree H x) + (restrict H S).card + 13 ≤ H.card := by
  have hl := (hb (V \ S) sdiff_subset (by rw [card_sdiff_of_subset hs,hv,hc])).1
  have he := h.complement_count S
  rw [hc,show Nat.choose 6 2 = 15 by decide] at he
  omega

theorem full_six (hb : Min17 V H) (hs : S ⊆ fullPoints V H)
    (hn : 6 ≤ (fullPoints V H).card) (hc : S.card ≤ 6) :
    (restrict H S).card + 79 ≤ H.card := by
  obtain ⟨U,hu,hp,he⟩ := exists_subsuperset_card_eq hs hc hn
  have hl := h.six_bound hv hb (full_sub hp) he
  rw [full_sum hp,he] at hl
  have := card_le_card (restrict_mono H hu)
  omega

end System

end A401266Lean
