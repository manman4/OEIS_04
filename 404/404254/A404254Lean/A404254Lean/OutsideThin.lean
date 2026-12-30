import A404254Lean.NoPolePair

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

theorem poleEquality (c : H.Chart s f) (m : x ∈ V \ s) (l : i ∈ base)
    (d : f i ∈ G.miss s x) (e : f (opposite i) ∈ G.miss s x) :
    PolePair f (G.miss s x) := by
  have neq : f i ≠ f (opposite i) := fun u' =>
    (oppNe l) (c.inj l (anti_mem l) u').symm
  have off : ¬H.adj (f i) (f (opposite i)) := by
    rw [c.chartEdge l (anti_mem l)]
    exact anti_not_adj l
  refine ⟨i,l,Subset.antisymm ?_ (insert_subset d (singleton_subset_iff.mpr e))⟩
  intro t n
  by_contra a'
  rw [mem_insert,mem_singleton,not_or] at a'
  obtain ⟨u',v'⟩ := mem_inter.mp (h.otherCommon m d e neq off n a'.1 a'.2)
  exact ((c.splitPoles l (G.miss_subset s x n)).mpr
    (.inr (mem_filter.mp v').2)).2 (mem_filter.mp u').2

theorem outsideThin : ¬G.tri (V \ s) := by
  rintro ⟨x,m,y,n,z,l,xy,xz,yz⟩
  obtain ⟨f,c⟩ := h.red.hasChart
  obtain ⟨i,hi,j,hj,e,r⟩ := h.edgeCover c m n xy
  obtain ⟨u,hu,v,hv,d,q'⟩ := h.edgeCover c n l yz
  obtain ⟨a',b'⟩ := h.forceOppEdge c m n xy hi hj e r
  obtain ⟨p',r'⟩ := h.forceOppEdge c m l xz hi hj e r
  obtain ⟨t',w'⟩ := h.forceOppEdge c n l yz hu hv d q'
  have z' := h.noPoleNeighbor c l m
  have nu : f u ∉ G.miss s z :=
    fun u' => z' (h.poleEquality c l hu u' t') (G.symm xz)
  have nv : f v ∉ G.miss s z :=
    fun v' => z' (h.poleEquality c l hv v' w') (G.symm xz)
  have meet := h.red.diamondEdges (c.onBase hu) (c.onBase hv) d (q' a') (q' b')
    ((c.oppositeEdges hi hj).mpr e)
  rcases meet with o|o|o|o
  · exact nu (o ▸ p')
  · exact nv (o ▸ p')
  · exact nu (o ▸ r')
  exact nv (o ▸ r')

end Patch
end A404254Lean.Graph
