import A404254Lean.NoPathSix
import A404254Lean.SmallSplit
import A404254Lean.TriangleCount

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace Reduced
variable (g : G.Reduced s)
include g

theorem residualSix (m : x ∈ s) {A : Vertices} (sub : A ⊆ G.nbr s x)
    (q : G.indep (G.nbr s x \ A)) :
    G.hits (s \ insert x A) 6 ∧ (s \ insert x A).card + A.card + 1 = 12 ∧ 2 ≤ A.card := by
  have sub' : insert x A ⊆ s := insert_subset m (Subset.trans sub (nbr_subset ..))
  have out : x ∉ A := fun h => G.loop _ (mem_filter.mp (sub h)).2
  have n := card_sdiff_of_subset sub'
  rw [card_insert_of_notMem out,g.size] at n
  have b := card_le_card sub'
  rw [card_insert_of_notMem out,g.size] at b
  have h : G.hits (s \ insert x A) 6 := by
    refine covered m g.hit sdiff_subset (by simp) (indep_sub ?_ q)
    intro t e
    obtain ⟨u',r⟩ := mem_filter.mp e
    obtain ⟨l,o⟩ := mem_sdiff.mp u'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,r⟩,fun t' => o (mem_insert_of_mem t')⟩
  have lim := p6_limit (free_sub sdiff_subset g.free) h
  exact ⟨h,by omega,by omega⟩

theorem noBipartition (m : x ∈ s) {A B : Vertices} (eq : A ∪ B = G.nbr s x)
    (d : Disjoint A B) (ia : G.indep A) (ib : G.indep B) (a : A.card ≤ 2) : False := by
  have sub : A ⊆ G.nbr s x := by rw [← eq]; exact subset_union_left
  have b : G.indep (G.nbr s x \ A) := by
    rw [← eq]
    exact indep_sub (fun _ h =>
      (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2) ib
  obtain ⟨h,n,_⟩ := g.residualSix m sub b
  have pos : B.Nonempty := by
    by_contra t'
    have ind : G.indep (G.nbr s x \ ∅) := by
      rw [← eq,not_nonempty_iff_eq_empty.mp t',union_empty,sdiff_empty]
      exact ia
    have lim := (g.residualSix m (empty_subset _) ind).2.2
    simp at lim
  obtain ⟨u,ub⟩ := pos
  have ul : u ∈ G.nbr s x := by rw [← eq]; exact mem_union_right _ ub
  obtain ⟨us,xu⟩ := mem_filter.mp ul
  have um : u ∈ s \ insert x A := mem_sdiff.mpr ⟨us,by
    simp [(ne xu).symm,disjoint_right.mp d ub]⟩
  have lower := p6_min (free_sub sdiff_subset g.free) h (by omega) um
  obtain ⟨v,w⟩ := card_pos.mp (g.book m us xu).1
  obtain ⟨vl,vu⟩ := mem_inter.mp w
  have va : v ∈ A := by
    rw [← eq] at vl
    exact (mem_union.mp vl).resolve_right (fun e => ib ub e (mem_filter.mp vu).2)
  have z : ({x,v} : Vertices) ⊆ G.nbr (insert x A) u := by
    simp [insert_subset_iff,nbr,va,G.symm xu,(mem_filter.mp vu).2]
  have t := card_le_card z
  simp [ne (mem_filter.mp vl).2] at t
  have upper := g.maxFive _ us
  have add := deg_split (insert_subset m (Subset.trans sub (nbr_subset ..))) G u
  omega

theorem allPentagons (m : x ∈ s) : ∃ f, G.CycleOrder (G.nbr s x) 4 f := by
  have d := g.maxFive x m
  refine (small_split (g.local_bound m).1 d).resolve_right ?_
  rintro ⟨A,B,eq,h,i',j'⟩
  rw [← eq,card_union_of_disjoint h] at d
  by_cases a : A.card ≤ 2
  · exact g.noBipartition m eq h i' j' a
  exact g.noBipartition m ((union_comm ..).trans eq) h.symm j' i' (by omega)

end Reduced
end A404254Lean.Graph
