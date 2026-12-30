import A404254Lean.MissedTriple

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

theorem lonePairThin (b' : H.indep B) (d : Disjoint B (H.diamond s u v))
    (sub : B ⊆ s) (off : ¬H.adj z u) (no : ¬H.adj z v) :
    ¬H.tri ({z,u,v} ∪ B) := by
  have t' : ¬H.tri B := fun t => by
    obtain ⟨i,m,j,n,_,_,e,_⟩ := t
    exact b' m n e
  rw [insert_union,insert_union,singleton_union,tri_insert_iff]
  apply not_or.mpr
  constructor
  · apply pair_thin.mpr
    refine ⟨t',indep_sub (nbr_subset ..) b',indep_sub (nbr_subset ..) b',?_⟩
    rintro _ ⟨i,h⟩
    obtain ⟨a',b''⟩ := mem_inter.mp h
    obtain ⟨m,e⟩ := mem_filter.mp a'
    exact disjoint_left.mp d m (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
      ⟨mem_filter.mpr ⟨sub m,e⟩,mem_filter.mpr ⟨sub m,(mem_filter.mp b'').2⟩⟩)))
  apply indep_no_edge.mp
  apply indep_sub _ b'
  intro i h
  obtain ⟨m,e⟩ := mem_filter.mp h
  rw [mem_insert,mem_insert] at m
  exact (m.resolve_left (fun k' => off (k' ▸ e))).resolve_left fun k' => no (k' ▸ e)

namespace Patch
variable (h : Patch G H V s)
include h

theorem missedMatching (m : x ∈ V \ s) (a' : z ∈ G.miss s x) (u' : u ∈ G.miss s x)
    (v' : v ∈ G.miss s x) (zu : z ≠ u) (zv : z ≠ v)
    (off : ¬H.adj z u) (no : ¬H.adj z v) : u = v := by
  by_contra uv
  have sub : ({z,u,v} : Vertices) ⊆ G.miss s x := by simp [insert_subset_iff,a',u',v']
  have c := triple_card zu zv uv
  have e : H.adj u v := by
    by_contra ne'
    apply h.noMissedTriple m sub c
    apply indep_insert (indep_pair ne')
    intro i t'
    rw [mem_insert,mem_singleton] at t'
    rcases t' with rfl|rfl
    · exact off
    exact no
  obtain ⟨A,B,d,ha,hb⟩ := h.twoSpares (miss_subset G s x u') (miss_subset G s x v') e
  have avoid : ∃ Y : Vertices, z ∉ Y ∧ Y ⊆ s ∧ Y.card = 3 ∧ G.indep Y ∧
      Disjoint Y (H.diamond s u v) := by
    by_cases k' : z ∈ A
    · exact ⟨B,disjoint_left.mp d k',hb⟩
    exact ⟨A,k',ha⟩
  obtain ⟨Y,out,ys,sz,ind,sep⟩ := avoid
  have dis : Disjoint ({z,u,v} : Vertices) Y := by
    have t' := disjoint_right.mp sep
    have a : u ∉ Y := t' (mem_insert_self ..)
    have b : v ∉ Y := t' (mem_insert_of_mem (mem_insert_self ..))
    simp [out,a,b]
  have hi : H.indep Y := fun _ p' _ q' adj => ind p' q' (h.back (ys p') (ys q') adj)
  exact lonePairThin hi sep ys off no (h.seventhPoint m sub c ys sz dis ind)

end Patch
end A404254Lean.Graph
