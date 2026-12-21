import A401266Lean.SeventeenInput
import A401266Lean.Restriction

/-! Partition the pairs unused in a restriction into globally unused pairs and
rows of outside points. Different rows need only be edge-disjoint. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem pair_partition (T : Points) :
    (unused H T).card + (restrict H T).card * 3 +
      ∑ x ∈ V \ T, (row H T x).card = T.card.choose 2 := by
  let A := (V \ T).biUnion (row H T)
  have hd : ((V \ T : Points) : Set ℕ).PairwiseDisjoint (row H T) :=
    fun _ ha _ _ hn => h.rows_disjoint (mem_sdiff.mp ha).2 hn
  have sep : Disjoint (unused H T) A := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,hr⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hp).2 _ (mem_row.mp hr).2.2 (subset_insert _ _)
  have he : unused (restrict H T) T = unused H T ∪ A := by
    ext p
    constructor
    · intro hp
      by_cases hg : p ∈ unused H T
      · exact mem_union_left _ hg
      obtain ⟨hc,hn⟩ := mem_filter.mp hp
      have hused : ¬ (∀ e ∈ H, ¬ p ⊆ e) := fun hu => hg (mem_filter.mpr ⟨hc,hu⟩)
      push Not at hused
      obtain ⟨e,he,hpe⟩ := hused
      have ne : ¬ e ⊆ T := fun het => hn e (mem_restrict.mpr ⟨he,het⟩) hpe
      obtain ⟨x,hx⟩ := sdiff_nonempty.mpr ne
      obtain ⟨hx,hnx⟩ := mem_sdiff.mp hx
      obtain ⟨hs',hc'⟩ := mem_powersetCard.mp hc
      have hxp : x ∉ p := fun hy => hnx (hs' hy)
      have eq := eq_of_subset_of_card_le (insert_subset hx hpe)
        (by rw [card_insert_of_notMem hxp,hc',h.triple e he])
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨h.inside _ he hx,hnx⟩,
        mem_row.mpr ⟨hs',hc',by rwa [eq]⟩⟩)
    · intro hp
      rcases mem_union.mp hp with hg | ha
      · obtain ⟨hc,hn⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨hc,fun t ht => hn t (mem_restrict.mp ht).1⟩
      obtain ⟨x,hx,hr⟩ := mem_biUnion.mp ha
      obtain ⟨hp,hc,_⟩ := mem_row.mp hr
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hp,hc⟩,(h.row_unused (mem_sdiff.mp hx).2 hr).2⟩
  have hc := (h.restrictTo T).pair_count
  rw [he,card_union_of_disjoint sep,show A.card = _ from card_biUnion hd] at hc
  omega

end System

end A401266Lean
