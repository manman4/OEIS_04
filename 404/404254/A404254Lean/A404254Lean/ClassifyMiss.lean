import A404254Lean.DiamondCover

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

theorem otherCommon (m : x ∈ V \ s) (u' : u ∈ G.miss s x) (v' : v ∈ G.miss s x)
    (d : u ≠ v) (no : ¬H.adj u v) (t' : t ∈ G.miss s x) (tu : t ≠ u) (tv : t ≠ v) :
    t ∈ H.nbr s u ∩ H.nbr s v := by
  have a' : H.adj u t := by
    by_contra e
    exact tv (h.missedMatching m u' t' v' tu.symm d e no)
  have b' : H.adj v t := by
    by_contra e
    exact tu (h.missedMatching m v' t' u' tv.symm d.symm e (fun f' => no (H.symm f')))
  have k' := G.miss_subset s x t'
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨k',a'⟩,mem_filter.mpr ⟨k',b'⟩⟩

theorem classifyMiss (c : H.Chart s f) (m : x ∈ V \ s) :
    H.UnderEdge s (G.miss s x) ∨ PolePair f (G.miss s x) := by
  by_cases a' : H.clique (G.miss s x)
  · exact .inl (h.red.cliqueCover (miss_subset ..) a')
  unfold clique at a'
  simp only [not_forall] at a'
  obtain ⟨u,um,v,vm,d,no⟩ := a'
  obtain ⟨i,hi,rfl⟩ := c.indexOf (G.miss_subset s x um)
  obtain ⟨j,hj,rfl⟩ := c.indexOf (G.miss_subset s x vm)
  have w {t : ℕ} := h.otherCommon (t := t) m um vm d no
  by_cases o : j = opposite i
  · subst j
    refine .inr ⟨i,hi,Subset.antisymm ?_ (insert_subset um (singleton_subset_iff.mpr vm))⟩
    intro t n
    by_contra k'
    rw [mem_insert,mem_singleton,not_or] at k'
    obtain ⟨l,r'⟩ := mem_inter.mp (w n k'.1 k'.2)
    have q' := (c.splitPoles hi (G.miss_subset s x n)).mpr (.inr (mem_filter.mp r').2)
    exact q'.2 (mem_filter.mp l).2
  have di : i ≠ j := fun eq => d (congrArg f eq)
  have off := fun e => no ((c.chartEdge hi hj).mpr e)
  obtain ⟨l,y'⟩ := c.commonClique hi hj di off o
  exact .inl (commonCover (c.onBase hi) (c.onBase hj) l y' (fun t => w (t := t)))

end Patch
end A404254Lean.Graph
