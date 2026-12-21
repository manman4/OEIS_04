import A401266Lean.RestoreBounds

/-! The bit positions in the final independent-set count are indexed by all nine-subsets. Union counts a set only once even when it contains several triples. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace NineColumns

def column (V : Points) (x : ℕ) : Family :=
  (V.powersetCard 9).filter (fun s => x ∈ s)

def containing (V t : Points) : Family :=
  (V.powersetCard 9).filter (fun s => t ⊆ s)

def covered (V : Points) (H : Family) : Family :=
  H.biUnion (containing V)

theorem intersection {z : ℕ} :
    column V x ∩ column V y ∩ column V z = containing V {x,y,z} := by
  ext s
  simp only [column,containing,mem_inter,mem_filter,insert_subset_iff,singleton_subset_iff]
  tauto

theorem three_columns (h : System V H) {t : Points} (ht : t ∈ H) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ t = {i,j,k} ∧
      containing V t = column V i ∩ column V j ∩ column V k := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (h.triple _ ht)
  exact ⟨i,j,k,ij,ik,jk,rfl,intersection.symm⟩

theorem covered_sub : covered V H ⊆ V.powersetCard 9 := by
  intro s hs
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hs
  exact (mem_filter.mp ht).1

theorem remaining : V.powersetCard 9 \ covered V H = targets V H 9 := by
  ext s
  simp only [mem_sdiff,covered,mem_biUnion,containing,mem_filter,mem_powersetCard,
    mem_targets,Free]
  grind

theorem count :
    V.card.choose 9 - (covered V H).card = (targets V H 9).card := by
  rw [← remaining,card_sdiff_of_subset covered_sub,card_powersetCard]

theorem positive_iff (h : System V H) :
    0 < V.card.choose 9 - (covered V H).card ↔ 9 ≤ alpha V H := by
  rw [count,card_pos,le_alpha_iff h]
  exact ⟨fun ⟨_,hs⟩ => ⟨_,mem_targets.mp hs⟩,fun ⟨_,hs⟩ => ⟨_,mem_targets.mpr hs⟩⟩

theorem witness (sub : T ⊆ V) (w : U ∈ targets T (restrict H T) 9) :
    9 ≤ alpha V H := by
  obtain ⟨ut,fw,cw⟩ := mem_targets.mp w
  exact cw ▸ le_alpha (ut.trans sub) ((free_restrict ut).mp fw)

theorem exclude (h : System V H) (sub : T ⊆ V)
    (pos : 0 < T.card.choose 9 - (covered T (restrict H T)).card) :
    ¬ alpha V H ≤ 8 := by
  have lower := ((positive_iff (h.restrictTo T)).mp pos).trans (alpha_restrict_le sub)
  omega

end NineColumns

end A401266Lean
