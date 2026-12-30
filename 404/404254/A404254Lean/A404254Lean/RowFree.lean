import A404254Lean.RowData

namespace A404254Lean.TwentyOne
open Finset Graph
open scoped Classical
variable {s u : Vertices}

theorem row_free (n : s.card = 7) (r : ∀ x ∈ s, (G.compl.nbr s x).card = 2) :
    G.free s 4 := by
  intro t ht c
  have v := volume_balance ht r
  rw [vol_zero (indep_compl_iff.mpr c),card_sdiff_of_subset ht,n] at v
  omega

theorem a_free : G.free A 4 := by
  apply row_free (by decide)
  intro x hx
  have eq : G.compl.nbr A x = A.filter (fun j => x ≠ j ∧ edge x j ≠ true) := by
    ext; simp [Graph.nbr,Graph.compl,G]
  rw [eq]
  exact (row_data ⟨x,mem_range.mp hx⟩).1

theorem c_free : G.free C 4 := by
  apply row_free (by decide)
  intro x hx
  obtain ⟨i,rfl⟩ := c_index hx
  have eq : G.compl.nbr C (14+i.val) =
      C.filter (fun j => 14+i.val ≠ j ∧ edge (14+i.val) j ≠ true) := by
    ext; simp [Graph.nbr,Graph.compl,G]
  rw [eq]
  exact (row_data i).2.1

theorem row_cross {v : ℕ} (hv : v ∈ u) (c : G.clique u)
    (out : v ∉ s) (h : ¬G.tri (G.nbr s v)) : (u ∩ s).card ≤ 2 := by
  by_contra! z
  have sub : u ∩ s ⊆ G.nbr s v := by
    intro j hj
    obtain ⟨ju,js⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨js,c hv ju (fun q => out (q.symm ▸ js))⟩
  exact h (tri_mono sub (clique_tri (clique_sub inter_subset_left c) z))

theorem ac_free : G.free AC 4 := by
  intro u sub k
  have ua : u ∩ A ⊆ u := inter_subset_left
  have uc : u ∩ C ⊆ u := inter_subset_left
  have a := a_free (u ∩ A) inter_subset_right (clique_sub ua k)
  have c := c_free (u ∩ C) inter_subset_right (clique_sub uc k)
  have r : u ⊆ (u ∩ A) ∪ (u ∩ C) := by
    intro x hx
    rcases mem_union.mp (sub hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have b := (card_le_card r).trans (card_union_le _ _)
  by_contra! z
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (u ∩ A).card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (u ∩ C).card by omega)
  obtain ⟨xu,xa⟩ := mem_inter.mp hx
  obtain ⟨wu,wc⟩ := mem_inter.mp hw
  have out {i} (hi : i ∈ A) : i ∉ C := by
    have := (rows i).1.mp hi
    rw [(rows i).2.2]; omega
  have c2 := row_cross xu k (out xa) (off_row xa)
  have a2 := row_cross wu k (fun h => out h wc) (off_row' wc)
  obtain ⟨p,q,pq,e⟩ := card_eq_two.mp (show (u ∩ A).card = 2 by omega)
  have hp : p ∈ u ∩ A := by simp [e]
  have hq : q ∈ u ∩ A := by simp [e]
  obtain ⟨pu,pa⟩ := mem_inter.mp hp
  obtain ⟨qu,qa⟩ := mem_inter.mp hq
  have incl : u ∩ C ⊆ coveredPair C p q := by
    intro i hi
    obtain ⟨iu,ic⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ic,k pu iu (fun f => out pa (f.symm ▸ ic))⟩,
      k qu iu (fun f => out qa (f.symm ▸ ic))⟩
  have small : (coveredPair C p q).card = 1 :=
    (pair_data ⟨p,mem_range.mp pa⟩ ⟨q,mem_range.mp qa⟩).1 (fun f => pq (congrArg Fin.val f))
  have := card_le_card incl
  omega


theorem middle_thin : ¬G.tri B := by
  apply thin_no_tri
  intro x hx y hy
  obtain ⟨by',e⟩ := mem_filter.mp hy
  obtain ⟨i,rfl⟩ := b_index hx
  obtain ⟨j,rfl⟩ := b_index by'
  exact (pair_data i j).2.2 e

theorem build21_free : G.free allV 5 := by
  intro u sub k
  obtain ⟨sb,b⟩ := split sub
  have l := clique_sub (show u \ B ⊆ u from sdiff_subset) k
  have d := ac_free _ sb l
  have c := free_three_iff.mpr middle_thin (u ∩ B) inter_subset_right
    (clique_sub inter_subset_left k)
  by_contra! n
  obtain ⟨x,y,xy,e⟩ := card_eq_two.mp (show (u ∩ B).card = 2 by omega)
  obtain ⟨xu,xb⟩ := mem_inter.mp (show x ∈ u ∩ B by simp [e])
  obtain ⟨yu,yb⟩ := mem_inter.mp (show y ∈ u ∩ B by simp [e])
  have t : u \ B ⊆ coveredPair AC x y := by
    intro w hw
    obtain ⟨wu,wo⟩ := mem_sdiff.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sb hw,k xu wu (fun f => wo (f ▸ xb))⟩,
      k yu wu (fun f => wo (f ▸ yb))⟩
  obtain ⟨i,rfl⟩ := b_index xb
  obtain ⟨j,rfl⟩ := b_index yb
  exact thin_no_tri ((pair_data i j).2.1 (k xu yu xy)) (tri_mono t (clique_tri l (by omega)))

theorem seven_witness : 7 ≤ G.b allV :=
  le_trans (show 7 ≤ B.card by decide) (card_le_b (by decide : B ⊆ allV) middle_thin)

end A404254Lean.TwentyOne
