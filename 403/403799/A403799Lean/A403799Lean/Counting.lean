import A403799Lean.Cherries

/-! Disjoint triangles, and the local cost of a repeated pair. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k}

theorem packed_edges (hn : 4 ≤ n) (hc : Valid c) (P : Finset (PairSet n))
    (hp : ∀ p ∈ P, Cherry c p) :
    (P.biUnion fun p => edges (support p)).card = 3 * P.card := by
  rw [card_biUnion]
  · calc
      _ = ∑ _p ∈ P, 3 := by
        apply sum_congr rfl
        intro p h
        rw [edges,card_powersetCard,(hp p h).2]
        decide
      _ = _ := by simp [Nat.mul_comm]
  · intro p h q h' hne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨a,b⟩ := mem_powersetCard.mp he
    have d := card_le_card (subset_inter a (mem_powersetCard.mp he').1)
    have u := triangles_linear hn hc (hp p h) (hp q h') hne
    omega

theorem packing_bound (hn : 4 ≤ n) (hc : Valid c) (P : Finset (PairSet n))
    (hp : ∀ p ∈ P, Cherry c p) : 3 * P.card ≤ n.choose 2 := by
  have h : (P.biUnion fun p => edges (support p)) ⊆ edges univ := by
    intro e he
    obtain ⟨p,_,h⟩ := mem_biUnion.mp he
    exact powersetCard_mono (subset_univ _) h
  simpa [packed_edges hn hc P hp,edges,card_powersetCard] using card_le_card h

/-- Extend a fixed support to four points by choosing the missing vertices. -/
theorem extension_count (s : Finset (Fin n)) (hs : s.card ≤ 4) :
    ((univ.powersetCard 4).filter fun t => s ⊆ t).card =
    (n - s.card).choose (4 - s.card) := by
  let U := (univ : Finset (Fin n)) \ s
  have hu : U.card = n - s.card := by simp [U,card_sdiff_of_subset]
  rw [← hu,← card_powersetCard]
  apply card_bij (fun t _ => t \ s)
  · intro t ht
    obtain ⟨ht,hst⟩ := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset hst,(mem_powersetCard.mp ht).2]⟩
  · intro t ht u hu' h
    have a := (mem_filter.mp ht).2
    have b := (mem_filter.mp hu').2
    exact (sdiff_union_of_subset a).symm.trans
      ((congrArg (· ∪ s) h).trans (sdiff_union_of_subset b))
  · intro t ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    have hd : Disjoint t s := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hsub hx)).2
    refine ⟨t ∪ s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
      subset_union_right⟩,?_⟩
    · rw [card_union_of_disjoint hd,hcard]; omega
    · ext x
      have : x ∈ t → x ∉ s := fun h => disjoint_left.mp hd h
      simp only [mem_sdiff,mem_union]
      tauto

end A403799
