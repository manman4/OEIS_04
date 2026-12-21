import A401266Lean.ThreeGroups

/-! Both links of nonadjacent points of degree three meet exactly two groups. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem exactly_two (hv : V.card ≤ 11) (ha : alpha V H + 4 ≤ V.card)
    (hc : H.card = 6) (hx : x ∈ V) (hd : degree H x = 3) :
    (reached (restrict H (V.erase x)) (row H (V.erase x) x)).card = 2 := by
  have g := h.three_groups hv ha hc hx hd
  obtain ⟨a,b,c,ab,_,_,hr⟩ := card_eq_three.mp g.pairs
  have h1 : a ∈ row H (V.erase x) x := by rw [hr]; simp
  have h2 : b ∈ row H (V.erase x) x := by rw [hr]; simp
  apply le_antisymm
  · by_contra! hn
    obtain ⟨C,hs,hk,hr'⟩ := g.reps_cover hn
    have := h.cover_lower (h.cover_rows hk hr')
    omega
  · apply (g.double h1 h2 ab).trans
    apply card_le_card
    intro t ht
    rcases mem_union.mp ht with ha|hb
    · exact mem_biUnion.mpr ⟨_,h1,ha⟩
    · exact mem_biUnion.mpr ⟨_,h2,hb⟩

theorem twelve_separate (hv : V.card = 12) (ha : alpha V H ≤ 7) (hc : H.card = 9)
    (hy : y ∈ V) (dy : degree H y = 3) (hx : x ∈ V.erase y)
    (dx : degree H x = 3) (hn : x ∉ neighbors H V y) :
    let S := (V.erase y).erase x
    ThreeGroups S (restrict H S) (row H S x) ∧
      (reached (restrict H S) (row H S x)).card = 2 := by
  let W := V.erase y
  let S := W.erase x
  have hw : W.card = 11 := by unfold W; rw [card_erase_of_mem hy,hv]
  have hwc : (restrict H W).card = 6 := by
    have := h.erase_count y
    unfold W
    omega
  have hwa : alpha W (restrict H W) + 4 ≤ W.card := by
    have hu : alpha W (restrict H W) ≤ 7 := (alpha_restrict_le (erase_subset _ _)).trans ha
    omega
  have hdx : degree (restrict H W) x = 3 := by
    have he := h.degree_erase (mem_erase.mp hx).1
    rw [if_neg hn,dx,Nat.add_zero] at he
    exact he
  have hk : restrict (restrict H W) S = restrict H S := by
    ext t
    rw [mem_restrict,mem_restrict,mem_restrict]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (erase_subset _ _)⟩,h.2⟩⟩
  have hr : row (restrict H W) S x = row H S x := by
    ext p
    rw [mem_row,mem_row,mem_restrict]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,
      insert_subset hx (h.1.trans (erase_subset _ _))⟩⟩
  change ThreeGroups S (restrict H S) (row H S x) ∧ (reached (restrict H S) (row H S x)).card = 2
  rw [← hk,← hr]
  exact ⟨(h.restrictTo W).three_groups hw.le hwa hwc hx hdx,
    (h.restrictTo W).exactly_two hw.le hwa hwc hx hdx⟩

end System

end A401266Lean
