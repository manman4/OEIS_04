import A401266Lean.FullSubsets

/-! For a full set of size seven or eight with 79 blocks, an outside point
of degree ten completes at most one internal pair. Each unit of degree
deficit can pay for at most three more completions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) (hb : Min17 V H) (hc : H.card = 79)
include h hv hb hc

theorem free_full : Free H (fullPoints V H) := by
  have := h.full_count hv
  intro p hp hs
  have hl := h.full_six hv hb hs (by omega) (by rw [h.triple p hp]; decide)
  have := card_pos.mpr (show (restrict H p).Nonempty from
    ⟨p,mem_restrict.mpr ⟨hp,Subset.rfl⟩⟩)
  omega

theorem one_pair (hx : x ∈ V \ fullPoints V H) (hd : degree H x = 10) :
    (row H (fullPoints V H) x).card ≤ 1 := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have many := h.full_count hv
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨sp,cp,bp⟩ := mem_row.mp hp
  obtain ⟨sq,cq,bq⟩ := mem_row.mp hq
  have le := card_union_le p q
  obtain ⟨S,hu,hs,he⟩ := exists_subsuperset_card_eq (union_subset sp sq)
    (show (p ∪ q).card ≤ 5 by omega) (by omega)
  have nx : x ∉ S := fun hx => hn (hs hx)
  have h6 := h.six_bound hv hb (insert_subset hx (full_sub hs))
    (by rw [card_insert_of_notMem nx,he])
  rw [sum_insert nx,full_sum hs,hd,he] at h6
  have lim : (restrict H (insert x S)).card ≤ 1 := by omega
  have eq := card_le_one.mp lim (insert x p) (mem_restrict.mpr
    ⟨bp,insert_subset_insert _ (subset_union_left.trans hu)⟩) (insert x q) (mem_restrict.mpr
    ⟨bq,insert_subset_insert _ (subset_union_right.trans hu)⟩)
  have np : x ∉ p := fun h => hn (sp h)
  have nq : x ∉ q := fun h => hn (sq h)
  simpa [np,nq] using congrArg (fun t : Points => t.erase x) eq

theorem outside_capacity (ha : alpha V H ≤ 8) (hx : x ∈ V \ fullPoints V H) :
    (row H (fullPoints V H) x).card + 3 * degree H x ≤ 31 := by
  obtain ⟨hxv,hn⟩ := mem_sdiff.mp hx
  have ub : (fullPoints V H).card ≤ 8 := (le_alpha (filter_subset _ _) (h.free_full hv hb hc)).trans ha
  have := h.row_size hn
  have := h.degree_bound hxv
  have dn : degree H x ≠ 11 := fun he => hn (mem_filter.mpr ⟨hxv,he⟩)
  by_cases hd : degree H x = 10
  · have := h.one_pair hv hb hc hx hd
    omega
  omega

end System

end A401266Lean
