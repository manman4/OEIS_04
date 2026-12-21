import A401266Lean.TwentyThree

/-! Inclusion-exclusion for the two sides of a partition. The unused pairs
in S are measured in the original system, before restriction. -/

namespace A401266Lean
open Finset

variable {V : Points} {H : Family}

theorem degree_sum_on (H : Family) (S : Points) :
    ∑ x ∈ S, degree H x = ∑ t ∈ H, (t ∩ S).card := by
  unfold degree
  conv_lhs => simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  conv_lhs => simp only [← sum_filter, ← card_eq_sum_ones]
  apply sum_congr rfl
  intro t _
  have he : S.filter (fun x => x ∈ t) = t ∩ S := by
    ext; simp [and_comm]
  rw [he]

theorem System.used_on (h : System V H) (S : Points) :
    (unused H S).card + ∑ t ∈ H, (t ∩ S).card.choose 2 = S.card.choose 2 := by
  let F := fun t : Points => (t ∩ S).powersetCard 2
  have hd : (H : Set Points).PairwiseDisjoint F := by
    intro a ha b hb hn
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpa,hc⟩ := mem_powersetCard.mp hp
    exact hn (linear_iff_unique_pair.mp h.linear p hc a ha b hb
      (hpa.trans inter_subset_left) ((mem_powersetCard.mp hq).1.trans inter_subset_left))
  have hs : H.biUnion F ⊆ S.powersetCard 2 := by
    intro p hp
    obtain ⟨t,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hp.trans inter_subset_right,hc⟩
  have hu : unused H S = S.powersetCard 2 \ H.biUnion F := by
    ext p
    simp only [unused,mem_filter,mem_sdiff,mem_biUnion,F,mem_powersetCard,subset_inter_iff]
    grind
  have he := card_biUnion hd
  simp only [F,card_powersetCard] at he
  rw [hu,card_sdiff_of_subset hs, ← he,Nat.sub_add_cancel (card_le_card hs),card_powersetCard]

private theorem contribution {t S : Points} (ht : t ⊆ V) (hc : t.card = 3) :
    (if t ⊆ V \ S then 1 else 0) + (t ∩ S).card + (if t ⊆ S then 1 else 0) =
    1 + (t ∩ S).card.choose 2 := by
  have h0 : t ⊆ V \ S ↔ (t ∩ S).card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty,disjoint_left]
    exact ⟨fun hs x hx => (mem_sdiff.mp (hs hx)).2,
      fun hn x hx => mem_sdiff.mpr ⟨ht hx,hn hx⟩⟩
  have h3 : t ⊆ S ↔ (t ∩ S).card = 3 := by
    constructor
    · intro hs; rwa [inter_eq_left.mpr hs]
    · intro hs
      exact (eq_of_subset_of_card_le inter_subset_left
        (show t.card ≤ (t ∩ S).card by omega)).symm.subset.trans inter_subset_right
  simp only [h0,h3]
  have hb : (t ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans hc.le
  have hh : (t ∩ S).card = 0 ∨ (t ∩ S).card = 1 ∨ (t ∩ S).card = 2 ∨ (t ∩ S).card = 3 := by omega
  rcases hh with he | he | he | he <;> rw [he] <;> decide

theorem System.complement_count (h : System V H) (S : Points) :
    (restrict H (V \ S)).card + (∑ x ∈ S, degree H x) +
      (unused H S).card + (restrict H S).card = H.card + S.card.choose 2 := by
  have hh := sum_congr (s₁ := H) (s₂ := H) rfl
    (fun t ht => contribution (S := S) (h.inside t ht) (h.triple t ht))
  simp only [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones] at hh
  have hu := h.used_on S
  rw [degree_sum_on]
  unfold restrict
  omega

theorem System.even_unused (h : System V H) (hv : V.card = 23) {x : ℕ} (hx : x ∈ V) :
    (V.erase x \ neighbors H V x).card % 2 = 0 := by
  rw [h.unused_degree hx,hv]
  omega

end A401266Lean
