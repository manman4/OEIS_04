import A404254Lean.InnerGroup

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem groupFree (mi : i ∈ C) :
    G.free (insert i (fullPart G C R ∪ partAt G C R i)) 3 := by
  have s' : (C.erase i).card = 2 := by rw [card_erase_of_mem mi,n]
  obtain ⟨j',k',d,e⟩ := card_eq_two.mp s'
  have mj : j' ∈ C.erase i := by rw [e]; simp
  have mk : k' ∈ C.erase i := by rw [e]; simp
  obtain ⟨ji,cj⟩ := mem_erase.mp mj
  obtain ⟨ki,ck⟩ := mem_erase.mp mk
  have f := nbr_free (show k' ∈ G.nbr V j' from mem_filter.mpr
    ⟨(h.cmem ck).1,h.farClique cj ck d⟩) (nbr_free (h.cmem cj).1 h.free)
  apply free_sub _ f
  apply insert_subset (mem_filter.mpr ⟨mem_filter.mpr
    ⟨(h.cmem mi).1,h.farClique cj mi ji⟩,h.farClique ck mi ki⟩)
  apply union_subset
  · intro l ml
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨h.restSubset (mem_filter.mp ml).1,G.symm (fullAdj n ml cj)⟩,G.symm (fullAdj n ml ck)⟩
  · intro l ml
    obtain ⟨r,b'⟩ := mem_filter.mp ml
    have aj : j' ∈ G.nbr C l := by rw [b']; exact mj
    have ak : k' ∈ G.nbr C l := by rw [b']; exact mk
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨h.restSubset r,G.symm (mem_filter.mp aj).2⟩,G.symm (mem_filter.mp ak).2⟩

theorem remSizes (mx : x ∈ R) (d : (G.nbr C x).card = 2) (mi : i ∈ G.nbr C x) :
    (remPart G C R x ∩ partAt G C R i).card ≤ 2 ∧
    (remPart G C R x \ partAt G C R i).card ≤ 4 ∧
    ((remPart G C R x).card = 6 → (remPart G C R x ∩ partAt G C R i).card = 2) := by
  obtain ⟨a',b'⟩ := h.innerGroup n mx d mi
  have t' := h.groupFree n (mem_filter.mp mi).1 _
    (Subset.trans inter_subset_right (Subset.trans subset_union_right (subset_insert ..))) a'
  have l := h.free _ (fun _ m => h.restSubset (remMem (mem_sdiff.mp m).1).1) b'
  have eq := card_sdiff_add_card_inter (remPart G C R x) (partAt G C R i)
  omega

theorem pairLoss (mx : x ∈ R) (d : (G.nbr C x).card = 2) :
    (remPart G C R x).card ≤ 6 ∧ 1 + both G u v x ≤ losses G C R x := by
  obtain ⟨i',mi⟩ := card_pos.mp (show 0 < (G.nbr C x).card by omega)
  obtain ⟨l,r,_⟩ := h.remSizes n mx d mi
  have eq := card_sdiff_add_card_inter (remPart G C R x) (partAt G C R i')
  have f := h.missFloor n mx
  have c := remCount G C R x
  omega

end FarPair

end A404254Lean.Graph
