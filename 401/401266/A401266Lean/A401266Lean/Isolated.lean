import A401266Lean.DeletionCounts

/-! An isolated block is disjoint from every other block. Six blocks
on eleven points of degree at most two force such a block when α ≤ 7. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def Isolated (H : Family) (T : Points) : Prop :=
  T ∈ H ∧ ∀ U ∈ H, U ≠ T → Disjoint T U

theorem Isolated.one (hi : Isolated H T) (hx : x ∈ T) : degree H x = 1 := by
  apply card_eq_one.mpr
  refine ⟨T,?_⟩
  ext U
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hu,hm⟩
    by_contra hn
    exact disjoint_left.mp (hi.2 _ hu hn) hx hm
  · rintro rfl
    exact ⟨hi.1,hx⟩

namespace System
variable (h : System V H)
include h

theorem remove_isolated (hi : Isolated H T) :
    restrict H (V \ T) = H.erase T := by
  ext U
  rw [mem_restrict,mem_erase]
  constructor
  · rintro ⟨hu,hs⟩
    refine ⟨?_,hu⟩
    rintro rfl
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by rw [h.triple _ hu]; decide)
    exact (mem_sdiff.mp (hs hy)).2 hy
  · rintro ⟨hn,hu⟩
    exact ⟨hu,fun _ hm => mem_sdiff.mpr ⟨h.inside _ hu hm,
      fun ht => disjoint_left.mp (hi.2 _ hu hn) ht hm⟩⟩

theorem six_isolated (hv : V.card = 11) (ha : alpha V H ≤ 7) (hc : H.card = 6)
    (hd : ∀ x ∈ V, degree H x ≤ 2) : ∃ T, Isolated H T := by
  by_contra! hn
  have lower := h.graph_lower hd
  have pos : ∀ T ∈ H, 1 ≤ Matching.deg (intersectionGraph V H) T := by
    intro T ht
    have hh : ¬ ∀ U ∈ H, U ≠ T → Disjoint T U := fun hi => hn T ⟨ht,hi⟩
    push Not at hh
    obtain ⟨U,hu,ne,hint⟩ := hh
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hint
    have he := (h.intersection_iff hd ht hu (Ne.symm ne)).mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨he,by simp⟩⟩
  obtain ⟨C,he,hcov⟩ := h.perfect_cover (Matching.six graph_sub hc (by omega)
    (fun _ ht => ⟨pos _ ht,h.intersection_cap ht⟩))
  have := h.cover_lower hcov
  omega

theorem twelve_max (hv : V.card = 12) (ha : alpha V H ≤ 7) (hc : H.card = 9) :
    (∀ x ∈ V, degree H x ≤ 3) ∧ ∃ x ∈ V, degree H x = 3 := by
  have cap : ∀ x ∈ V, degree H x ≤ 3 := by
    intro x hx
    have := h.twelve_deletion hv ha x hx
    have := h.erase_count x
    omega
  refine ⟨cap,?_⟩
  by_contra! hn
  have le := sum_le_sum (s:=V) (f:=degree H) (g:=fun _ => 2)
    (fun x hx => by change degree H x ≤ 2; have := cap x hx; have := hn x hx; omega)
  rw [h.degree_sum,sum_const_nat (m:=2) (fun _ _ => rfl),hv,hc] at le
  omega

theorem twelve_adjacent (hv : V.card = 12) (ha : alpha V H ≤ 7) (hc : H.card = 9)
    (hx : x ∈ V) (hd : degree H x = 3)
    (had : ∀ y ∈ V.erase x, degree H y = 3 → y ∈ neighbors H V x) :
    ∃ T, Isolated (restrict H (V.erase x)) T := by
  have he := h.erase_count x
  apply (h.restrictTo (V.erase x)).six_isolated (by rw [card_erase_of_mem hx,hv])
    ((alpha_restrict_le (erase_subset _ _)).trans ha) (by omega)
  intro y hy
  have cap := (h.twelve_max hv ha hc).1 _ (mem_erase.mp hy).2
  have eq := h.degree_erase (mem_erase.mp hy).1
  have := had _ hy
  by_cases h3 : degree H y = 3
  · rw [if_pos (this h3)] at eq
    omega
  · omega

end System

end A401266Lean
