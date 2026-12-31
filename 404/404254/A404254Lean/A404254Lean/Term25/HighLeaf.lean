import A404254Lean.Term25.CatalogOutput
import A404254Lean.Term25.Extensions

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {G : Graph} {H D A J : Vertices} {c : Catalogues}

def HighLeaf (c : Catalogues) (G : Graph) (H D : Vertices) :=
  (∃ i, Entry G H (c.first i)) ∧
  ∃ v ∉ H ∪ D, ∀ P ⊆ D, G.nbr (H ∪ P) v = H ∧ Bad G (insert v (H ∪ P)) ∧
    LocalRows G H P ∧ SeesTwo G (insert v (H ∪ P))

theorem high_leaf (o : CatalogChecks c) (h : SmallHigh G H D) : HighLeaf c G H D := by
  obtain ⟨v,t,e,b,a⟩ := h.center
  refine ⟨(ten_classes o h.size h.inside h.indep).1,v,t,?_⟩
  have l : v ∈ insert v (H ∪ D) := mem_insert_self ..
  have eq : G.nbr (insert v (H ∪ D)) v = H := by
    unfold nbr
    rw [filter_insert,if_neg (G.loop v)]
    exact e
  intro P p
  have sub := insert_subset_insert v (union_subset_union (Subset.refl H) p)
  have q : P ⊆ G.miss (insert v (H ∪ D)) v := by
    intro x m
    have k := mem_union_right H (p m)
    exact mem_filter.mpr ⟨mem_insert_of_mem k,fun d => t (d ▸ k),
      fun j => disjoint_left.mp h.dis (e ▸ (show x ∈ G.nbr (H ∪ D) v from mem_filter.mpr ⟨k,j⟩)) (p m)⟩
  have r := local_rows b a l q
  rw [eq] at r
  refine ⟨?_,b.sub sub,r,a.sub sub⟩
  apply Subset.antisymm
  · exact Subset.trans (filter_subset_filter _ (union_subset_union (Subset.refl H) p)) (show G.nbr (H ∪ D) v ⊆ H by rw [e])
  intro i m
  have j : i ∈ G.nbr (H ∪ D) v := e.symm ▸ m
  exact mem_filter.mpr ⟨mem_union_left _ m,(mem_filter.mp j).2⟩

end A404254Lean.Term25
