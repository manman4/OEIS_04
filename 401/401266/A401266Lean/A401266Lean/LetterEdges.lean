import A401266Lean.LetterCounts

namespace A401266Lean.FourLetters
open Finset

def forbidden (i j k l : ℕ) : Family :=
  {{arr i j,arr j i}, {arr i k,arr j l}, {arr i l,arr j k}}

theorem three_groups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    ∃ k ∈ I, ∃ l ∈ I,
      (forbidden i j k l).card = 3 ∧
      outgoing i ∩ outgoing j = ∅ ∧
      (forbidden i j k l).biUnion id = outgoing i ∪ outgoing j ∧
      ∀ p ∈ forbidden i j k l, p.card = 2 ∧ insert (edge i j) p ∈ blocks := by
  decide +kernel

theorem edge_bound {S : Points} (hf : Free blocks S) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (he : edge i j ∈ S) :
    r S i + r S j ≤ 3 := by
  obtain ⟨k,_,l,_,hc,hd,hu,hb⟩ := three_groups i hi j hj hne
  let P := forbidden i j k l
  have small : ∀ p ∈ P, (p ∩ S).card ≤ 1 := by
    intro p hp
    obtain ⟨h2,ht⟩ := hb p hp
    by_contra! h
    have heq := eq_of_subset_of_card_le (inter_subset_left : p ∩ S ⊆ p)
      (by omega)
    exact hf _ ht (insert_subset he (heq ▸ (inter_subset_right : p ∩ S ⊆ S)))
  have dis : Disjoint (outgoing i ∩ S) (outgoing j ∩ S) :=
    (disjoint_iff_inter_eq_empty.mpr hd).mono inter_subset_left inter_subset_left
  have incl : (outgoing i ∪ outgoing j) ∩ S ⊆ P.biUnion (fun p => p ∩ S) := by
    intro x hx
    obtain ⟨hx,hs⟩ := mem_inter.mp hx
    rw [← hu] at hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨_,hp,mem_inter.mpr ⟨hx,hs⟩⟩
  unfold r
  rw [← card_union_of_disjoint dis,← union_inter_distrib_right]
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum small).trans (by simpa [P] using hc.le)

theorem branches {S : Points} (hf : Free blocks S) :
    (∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ edge i j ∈ S ∧ r S i + r S j = 3) ∨
    ((E ∩ S).Nonempty ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → edge i j ∈ S → r S i + r S j ≤ 2) ∨
    E ∩ S = ∅ := by
  by_cases h : E ∩ S = ∅
  · exact Or.inr (Or.inr h)
  by_cases h3 : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ edge i j ∈ S ∧ r S i + r S j = 3
  · exact Or.inl h3
  refine Or.inr (Or.inl ⟨nonempty_iff_ne_empty.mpr h,?_⟩)
  intro i hi j hj hn he
  have hle := edge_bound hf hi hj hn he
  have hne : r S i + r S j ≠ 3 := fun eq => h3 ⟨i,hi,j,hj,hn,he,eq⟩
  omega

end A401266Lean.FourLetters
