import A401266Lean.SideCaps

/-! A six-set of full points with four triples needs three external completions. These must use three different deficient points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hb : Min17 V H) (hs : T ⊆ fullPoints V H) (ht : T.card = 6)
include h hv hc hb hs ht

theorem six_capacity (he : (restrict H T).card = 4) :
    (∑ x ∈ V \ T, (row H T x).card) = 3 ∧
    ∀ x ∈ V \ T, (row H T x).card ≤ 1 ∧
      (x ∈ fullPoints V H → (row H T x).card = 0) := by
  have sub := full_sub hs
  have eq : V \ (V \ T) = T := by ext; simp; grind
  have size : (V \ T).card = 17 := by rw [card_sdiff_of_subset sub,hv,ht]
  have lo := hb _ sdiff_subset size
  have ec := h.complement_count T
  have pc := h.pair_partition T
  rw [full_sum hs,h.full_pairs hv hs,card_empty,ht,show Nat.choose 6 2 = 15 by decide] at ec
  rw [h.full_pairs hv hs,card_empty,ht,show Nat.choose 6 2 = 15 by decide] at pc
  refine ⟨by omega,?_⟩
  intro x hx
  have le := lo.2 (by omega) x hx
  by_cases hf : x ∈ fullPoints V H
  · have hh := h.full_row hv sdiff_subset hx hf
    rw [eq,size] at hh
    omega
  have low := h.low_degree hv hc (show x ∈ deficient23 V H from
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hf⟩)
  have bound : ((V \ T).erase x \ neighbors H V x).card ≤ 2 :=
    (card_le_card (sdiff_subset_sdiff (erase_subset_erase x sdiff_subset) (Subset.refl _))).trans
      low.2.le
  have hh := h.row_balance sdiff_subset hx
  rw [eq,size,low.1] at hh
  exact ⟨by omega,fun a => (hf a).elim⟩

theorem six_on_side (hx : x ∈ deficient23 V H) (hy : y ∈ deficient23 V H)
    (ne : x ≠ y) (fx : Free (row H T x) T) (fy : Free (row H T y) T) :
    (restrict H T).card ≤ 3 := by
  have le := h.six_bound hv hb (full_sub hs) ht
  rw [full_sum hs,ht] at le
  by_contra! hn
  obtain ⟨tot,cap⟩ := h.six_capacity hv hc hb hs ht (by omega)
  let D := (deficient23 V H).erase x |>.erase y
  have dc : D.card = 2 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx,h.four_low hv hc]
  have bound (a : ℕ) (ha : a ∈ V \ T) :
      (row H T a).card ≤ if a ∈ D then 1 else 0 := by
    split
    · exact (cap _ ha).1
    next hm =>
      by_cases hit : a = x ∨ a = y
      · have f : Free (row H T a) T := hit.elim (fun e => e.symm ▸ fx) (fun e => e.symm ▸ fy)
        exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          (fun p hp => f p hp (mem_row.mp hp).1))).le
      have hf : a ∈ fullPoints V H := by
        by_contra nf
        exact hm (mem_erase.mpr ⟨fun e => hit (Or.inr e),mem_erase.mpr
          ⟨fun e => hit (Or.inl e),mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,nf⟩⟩⟩)
      exact ((cap _ ha).2 hf).le
  have he := sum_le_sum bound
  rw [tot,← sum_filter,← card_eq_sum_ones] at he
  have := he.trans (card_le_card (show (V \ T).filter (fun a => a ∈ D) ⊆ D from
    fun _ h => (mem_filter.mp h).2))
  omega

end System

end A401266Lean
