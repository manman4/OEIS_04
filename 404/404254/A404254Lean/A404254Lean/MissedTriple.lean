import A404254Lean.OppositeTriple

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

theorem seventhPoint (m : x ∈ V \ s) (a' : A ⊆ G.miss s x) (n : A.card = 3)
    (b' : B ⊆ s) (l : B.card = 3) (d : Disjoint A B) (ind : G.indep B) :
    H.tri (A ∪ B) := by
  obtain ⟨xv,xs⟩ := mem_sdiff.mp m
  have sub : A ∪ B ⊆ s := union_subset (Subset.trans a' (miss_subset ..)) b'
  have out : x ∉ A ∪ B := fun e => xs (sub e)
  have sz : (insert x (A ∪ B)).card = 7 := by
    rw [card_insert_of_notMem out,card_union_of_disjoint d,n,l]
  have hit := h.hit _ (insert_subset xv (Subset.trans sub h.sub)) sz
  have r : G.nbr (A ∪ B) x ⊆ B := by
    intro t e
    obtain ⟨q',z'⟩ := mem_filter.mp e
    exact (mem_union.mp q').resolve_left fun k' => (mem_filter.mp (a' k')).2.2 z'
  exact (h.unchanged sub).mp ((tri_insert_iff.mp hit).resolve_right
    (indep_no_edge.mp (indep_sub r ind)))

theorem noMissedTriple (m : x ∈ V \ s) (a' : A ⊆ G.miss s x) (n : A.card = 3) :
    ¬H.indep A := by
  intro independent
  obtain ⟨ia,B,b',l,d,ib⟩ := h.oppositeTriple (Subset.trans a' (miss_subset ..)) n independent
  have sub : A ∪ B ⊆ s := union_subset (Subset.trans a' (miss_subset ..)) b'
  exact no_tri_union ia ib ((h.unchanged sub).mpr (h.seventhPoint m a' n b' l d ib))

end Patch
end A404254Lean.Graph
