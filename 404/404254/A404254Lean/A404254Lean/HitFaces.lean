import A404254Lean.LargeMiss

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

theorem coversFaces (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y)
    (d : A ⊆ s) (t' : H.tri A) : (A ∩ (G.miss s x ∪ G.miss s y)).Nonempty := by
  obtain ⟨xv,xs⟩ := mem_sdiff.mp m
  obtain ⟨yv,ys⟩ := mem_sdiff.mp n
  have q' := (pair_clique (free_sub (insert_subset xv h.sub) h.free)
    (free_sub (insert_subset yv h.sub) h.free)).mp
    (free_sub (insert_subset xv (insert_subset yv h.sub)) h.free) xy
  by_contra bad
  apply q'
  apply tri_mono _ ((h.unchanged d).mpr t')
  intro z l
  have zx : z ≠ x := fun eq => xs (eq ▸ d l)
  have zy : z ≠ y := fun eq => ys (eq ▸ d l)
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨d l,?_⟩,mem_filter.mpr ⟨d l,?_⟩⟩
  · by_contra e
    exact bad ⟨z,mem_inter.mpr ⟨l,mem_union_left _ (mem_filter.mpr ⟨d l,zx,e⟩)⟩⟩
  by_contra e
  exact bad ⟨z,mem_inter.mpr ⟨l,mem_union_right _ (mem_filter.mpr ⟨d l,zy,e⟩)⟩⟩

theorem coveredTriple (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y)
    (i' : i ∈ s) (j' : j ∈ s) (k' : k ∈ s) (ij : H.adj i j) (ik : H.adj i k)
    (jk : H.adj j k) (a' : i ∉ G.miss s x) (b' : j ∉ G.miss s x)
    (c' : k ∉ G.miss s x) (r : i ∉ G.miss s y) :
    j ∈ G.miss s y ∨ k ∈ G.miss s y := by
  have sub : ({i,j,k} : Vertices) ⊆ s := by simp [insert_subset_iff,i',j',k']
  obtain ⟨w,l⟩ := h.coversFaces m n xy sub
    ⟨i,by simp,j,by simp,k,by simp,ij,ik,jk⟩
  obtain ⟨u',v'⟩ := mem_inter.mp l
  rw [mem_insert,mem_insert,mem_singleton] at u'
  rcases u' with rfl|rfl|rfl
  · exact False.elim (r ((mem_union.mp v').resolve_left a'))
  · exact .inl ((mem_union.mp v').resolve_left b')
  exact .inr ((mem_union.mp v').resolve_left c')

end Patch
end A404254Lean.Graph
