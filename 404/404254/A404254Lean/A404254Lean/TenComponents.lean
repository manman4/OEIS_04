import A404254Lean.StrandPartition

namespace A404254Lean
open Finset Graph

/-- Component proof of the order-ten lower bound. Among the disjoint
paths and cycles, only an odd cycle costs a vertex and it costs at least
seven vertices to have such a component. -/
theorem lower_ten_components : 5 ≤ F 10 := by
  apply F_lower_iff.mpr
  intro G V n g h
  obtain ⟨t,a⟩ := ten_complement n.ge g h
  have deg : ∀ v ∈ V, (G.compl.nbr V v).card ≤ 2 :=
    fun _ m => ten_low_degree n.ge t h a m
  obtain ⟨L,R,sub,l,r,d,_⟩ := strandPartition deg t h n.le
  have s' := card_union_le L R
  have b' := a L (Subset.trans subset_union_left sub) l
  have c' := a R (Subset.trans subset_union_right sub) r
  omega

end A404254Lean
