import A404254Lean.ForceOpposite

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

namespace Patch
variable (h : Patch G H V s)
include h

theorem coverSize (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y) :
    6 ≤ (G.miss s x ∪ G.miss s y).card := by
  let U := G.miss s x ∪ G.miss s y
  have sub : U ⊆ s := union_subset (miss_subset ..) (miss_subset ..)
  have d := card_sdiff_of_subset sub
  rw [h.red.size] at d
  change 6 ≤ U.card
  by_contra! small
  obtain ⟨A,a',l⟩ := exists_subset_card_eq (show 7 ≤ (s \ U).card by omega)
  have q' := Subset.trans a' sdiff_subset
  obtain ⟨i,t'⟩ := h.coversFaces m n xy q' (h.red.hit A q' l)
  obtain ⟨u',v'⟩ := mem_inter.mp t'
  exact (mem_sdiff.mp (a' u')).2 v'

theorem edgeCover (c : H.Chart s f) (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y) :
    ∃ i ∈ base, ∃ j ∈ base, H.adj (f i) (f j) ∧ G.miss s x ⊆ H.diamond s (f i) (f j) := by
  refine (h.indexedCover c m).resolve_right ?_
  rintro ⟨k,hk,r⟩
  rcases h.indexedCover c n with ⟨i,l,j,d,e,sub⟩|⟨u,_,q'⟩
  · obtain ⟨a',b'⟩ := h.forceOppEdge c n m (G.symm xy) l d e sub
    have ind : H.indep (G.miss s x) := by
      rw [r]
      apply indep_pair
      rw [c.chartEdge hk (anti_mem hk)]
      exact anti_not_adj hk
    exact ind a' b' ((c.oppositeEdges l d).mpr e)
  have lim := h.coverSize m n xy
  rw [r,q'] at lim
  have bound := card_union_le ({f k,f (opposite k)} : Vertices) {f u,f (opposite u)}
  have a' := card_insert_le (f k) ({f (opposite k)} : Vertices)
  have b' := card_insert_le (f u) ({f (opposite u)} : Vertices)
  rw [card_singleton] at a' b'
  omega

theorem noPoleNeighbor (c : H.Chart s f) (m : x ∈ V \ s) (n : y ∈ V \ s)
    (d : PolePair f (G.miss s x)) : ¬G.adj x y := by
  intro e
  obtain ⟨i,l,j,k',a',sub⟩ := h.edgeCover c n m (G.symm e)
  obtain ⟨u',v'⟩ := h.forceOppEdge c n m (G.symm e) l k' a' sub
  obtain ⟨w',q',r⟩ := d
  have ind : H.indep (G.miss s x) := by
    rw [r]
    apply indep_pair
    rw [c.chartEdge q' (anti_mem q')]
    exact anti_not_adj q'
  exact ind u' v' ((c.oppositeEdges l k').mpr a')

end Patch
end A404254Lean.Graph
