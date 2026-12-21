import A401266Lean.CutRows

/-! Points that can be added individually to an independent set.
Each excluded point needs its own pair, disjoint from the unused pairs. -/

namespace A401266Lean
open Finset

variable {V Q W : Points} {H : Family}

theorem System.extension_count (h : System V H) (hf : Free H Q) :
    ∃ S ⊆ V \ Q, (∀ x ∈ S, Free H (insert x Q)) ∧
      (V \ Q).card + (unused H Q).card ≤ S.card + Q.card.choose 2 := by
  classical
  let S := (V \ Q).filter (fun x => Free H (insert x Q))
  let B := (V \ Q) \ S
  refine ⟨S,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
  have hb : B.card = (V \ Q).card - S.card :=
    card_sdiff_of_subset (filter_subset _ _)
  have lower : B.card ≤ (B.biUnion (row H Q)).card := by
    have hd : (B : Set ℕ).PairwiseDisjoint (row H Q) := by
      intro x hx y _ hne
      exact h.rows_disjoint (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hne
    rw [card_biUnion hd]
    calc
      B.card = ∑ _ ∈ B, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
        by_contra! he
        apply hn
        refine mem_filter.mpr ⟨hv,(h.free_insert (S:=Q) Subset.rfl).mpr ⟨hf,?_⟩⟩
        rw [card_eq_zero.mp (show (row H Q x).card = 0 by omega)]
        simp [Free]
  have sub : B.biUnion (row H Q) ⊆ Q.powersetCard 2 \ unused H Q := by
    intro p hp
    obtain ⟨x,_,hr⟩ := mem_biUnion.mp hp
    obtain ⟨hs,h2,ht⟩ := mem_row.mp hr
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hs,h2⟩, fun hu =>
      (mem_filter.mp hu).2 _ ht (subset_insert _ _)⟩
  have hu : unused H Q ⊆ Q.powersetCard 2 := filter_subset _ _
  have small := lower.trans (card_le_card sub)
  rw [card_sdiff_of_subset hu,card_powersetCard] at small
  have := card_le_card hu
  rw [card_powersetCard] at this
  omega

theorem System.no_four_by_five (h : System V H) (hd : Disjoint Q W)
    (hc : Q.card = 4) (hb : Graph.CompleteBipartite W (residual H Q W) 4) : False := by
  obtain ⟨A,B,hu,hd',_,hb,he⟩ := hb
  have hs : B ⊆ W := hu ▸ (subset_union_right : B ⊆ A ∪ B)
  rw [Graph.cross_flip] at he
  have hp := side_pairs he hs hd'.symm
  have le := (card_le_card hp).trans card_biUnion_le
  have upper : ∑ x ∈ Q, (row H B x).card ≤ ∑ _ ∈ Q, (2 : ℕ) := by
    apply sum_le_sum
    intro x hx
    have := h.row_size (S := B) (disjoint_left.mp (hd.mono_right hs) hx)
    omega
  have hn := le.trans upper
  rw [card_powersetCard,hb,sum_const,hc] at hn
  exact (by decide : ¬ Nat.choose (4+1) 2 ≤ 4 • (2 : ℕ)) hn

theorem System.sixteen_pairs (h : System V H) (hv : V.card = 16)
    (ha : alpha V H ≤ 6) (hq : Q ⊆ V) (hc : Q.card = 4) (hf : Free H Q) :
    (unused H Q).card ≤ 2 := by
  by_contra! hn
  obtain ⟨S,hs,he,hm⟩ := h.extension_count hf
  rw [card_sdiff_of_subset hq,hv,hc,show Nat.choose 4 2 = 6 by decide] at hm
  obtain ⟨W,hw,h9⟩ := exists_subset_card_eq (show 9 ≤ S.card by omega)
  have hw' := hw.trans hs
  have hd : Disjoint Q W := disjoint_sdiff_self_right.mono_right hw'
  exact h.no_four_by_five hd hc (h.residual_bipartite hq
    (hw'.trans sdiff_subset) hd hf (by rw [hc]; exact ha)
    (fun _ hx => he _ (hw hx)) (by decide : 3 ≤ 4) hc h9).2

end A401266Lean
