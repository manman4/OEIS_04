import A401266Lean.FifteenFloor

/-! Complement counting bounds seven- and eight-point subsets. The correction is at most one when all deficient points present lie in a single missing pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem pair_adjustment {p : Points} (hp : p ∈ unused H V)
    (inc : T ∩ deficient23 V H ⊆ p) :
    (T ∩ deficient23 V H).card ≤ (unused H T).card + 1 := by
  obtain ⟨pp,hn⟩ := mem_filter.mp hp
  have cp := (mem_powersetCard.mp pp).2
  rcases eq_or_ssubset_of_subset inc with eq|lt
  · have sp : p ⊆ T := eq ▸ (show T ∩ deficient23 V H ⊆ T from inter_subset_left)
    have pos : 0 < (unused H T).card := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sp,cp⟩,hn⟩⟩
    rw [eq,cp]
    omega
  · have := card_lt_card lt
    omega

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (b17 : Min17 V H) (b15 : Min15 V H)
include h hv hc b17 b15

theorem local_bound (hs : T ⊆ V) (sz : T.card = 7 ∨ T.card = 8) :
    (restrict H T).card + (unused H T).card + 2 ≤ T.card + (T ∩ deficient23 V H).card := by
  have deg := h.degree_deficit hv hc hs
  have eq := h.complement_count T
  have cs := card_sdiff_of_subset hs
  rcases sz with s|s
  · have := h.min16 hv b17 (show V \ T ⊆ V from sdiff_subset) (by omega)
    rw [s,show Nat.choose 7 2 = 21 by decide] at eq
    omega
  · have := b15 (V \ T) sdiff_subset (by omega)
    rw [s,show Nat.choose 8 2 = 28 by decide] at eq
    omega

theorem side_caps {p : Points} (hp : p ∈ unused H V)
    (xs : T ⊆ V) (inc : T ∩ deficient23 V H ⊆ p) (sz : T.card = 7 ∨ T.card = 8) :
    (restrict H T).card + 1 ≤ T.card := by
  have := h.local_bound hv hc b17 b15 xs sz
  have := pair_adjustment hp inc
  omega

theorem full_caps (hs : T ⊆ fullPoints V H) (sz : T.card = 7 ∨ T.card = 8) :
    (restrict H T).card + 2 ≤ T.card := by
  have eq : T ∩ deficient23 V H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (hs (mem_inter.mp hx).1)
  have e := h.local_bound hv hc b17 b15 (full_sub hs) sz
  rw [eq,card_empty] at e
  omega

end System

end A401266Lean
