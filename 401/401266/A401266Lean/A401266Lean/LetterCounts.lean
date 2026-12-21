import A401266Lean.FourLetters

/-! Counting chosen vertices, edges, and arrows. -/

namespace A401266Lean.FourLetters
open Finset

def outgoing (i : ℕ) := (I.erase i).image (arr i)
def incoming (i : ℕ) := (I.erase i).image (fun j => arr j i)
def r (S : Points) (i : ℕ) := (outgoing i ∩ S).card
def s (S : Points) (i : ℕ) := (incoming i ∩ S).card

theorem size_split {S : Points} (hs : S ⊆ V) :
    S.card = (I ∩ S).card + (E ∩ S).card + (D ∩ S).card := by
  have he : (I ∩ S ∪ E ∩ S) ∪ D ∩ S = S := by
    rw [← union_inter_distrib_right,← union_inter_distrib_right]
    exact inter_eq_right.mpr hs
  have h1 : Disjoint I E := by rw [disjoint_iff_inter_eq_empty]; decide +kernel
  have h2 : Disjoint (I ∪ E) D := by rw [disjoint_iff_inter_eq_empty]; decide +kernel
  have h3 : Disjoint (I ∩ S ∪ E ∩ S) (D ∩ S) := by
    rw [← union_inter_distrib_right]
    exact h2.mono inter_subset_left inter_subset_left
  calc
    _ = ((I ∩ S ∪ E ∩ S) ∪ D ∩ S).card := congrArg Finset.card he.symm
    _ = _ := by rw [card_union_of_disjoint h3,
      card_union_of_disjoint (h1.mono inter_subset_left inter_subset_left)]

private theorem sum_arrows (S : Points) (g : ℕ → Points)
    (he : I.biUnion g = D) (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → g i ∩ g j = ∅) :
    (D ∩ S).card = ∑ i ∈ I, (g i ∩ S).card := by
  have hh : (I : Set ℕ).PairwiseDisjoint (fun i => g i ∩ S) := by
    intro i hi j hj hn
    exact (disjoint_iff_inter_eq_empty.mpr (hd i hi j hj hn)).mono
      inter_subset_left inter_subset_left
  rw [← card_biUnion hh,← he]
  apply congrArg Finset.card
  ext x
  simp only [mem_inter,mem_biUnion]
  grind

theorem degree_sums (S : Points) :
    (D ∩ S).card = ∑ i ∈ I, r S i ∧ (D ∩ S).card = ∑ i ∈ I, s S i := by
  exact ⟨sum_arrows S outgoing (by decide +kernel) (by decide +kernel),
    sum_arrows S incoming (by decide +kernel) (by decide +kernel)⟩

end A401266Lean.FourLetters
