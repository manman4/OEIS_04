import A404254Lean.BothSides

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem forcedEdge (ua : u ∈ G.nbr O a)
    (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (yz : y ≠ z) (off : ¬G.adj y z) (i : G.indep (G.nbr O b)) :
    ∃ w ∈ G.nbr O b, G.adj u w ∧ (G.adj u y ∨ G.adj w z) := by
  have uo := (mem_filter.mp ua).1
  have ny : y ∉ G.nbr O b := fun e => (mem_sdiff.mp n).2 (mem_union_right _ e)
  have nz : z ∉ G.nbr O b := fun e => (mem_sdiff.mp r).2 (mem_union_right _ e)
  have noA : ∀ t ∈ G.rest O a b, t ∉ G.nbr O a :=
    fun _ h e => (mem_sdiff.mp h).2 (mem_union_left _ e)
  have q : Disjoint (G.nbr O b) {y,z} := by
    apply disjoint_left.mpr
    intro w wb t
    rw [mem_insert,mem_singleton] at t
    exact t.elim (fun k => ny (k ▸ wb)) (fun k => nz (k ▸ wb))
  let W := G.nbr O b ∪ {y,z}
  have sub : W ⊆ O := union_subset (nbr_subset ..)
    (insert_subset (mem_sdiff.mp n).1 (singleton_subset_iff.mpr (mem_sdiff.mp r).1))
  have q' : ∀ t ∈ W, t ∉ G.nbr O a := by
    intro t h
    rw [show W = G.nbr O b ∪ {y,z} from rfl,mem_union,mem_insert,mem_singleton] at h
    rcases h with e|e|e
    · exact disjoint_right.mp p.sidesApart e
    · subst t; exact noA y n
    · subst t; exact noA z r
  have uW : u ∉ W := fun e => q' u e ua
  have size : (insert u W).card = 5 := by
    rw [card_insert_of_notMem uW]
    unfold W
    rw [card_union_of_disjoint q,p.swapEnds.sideSize]
    simp [yz]
  have thin := no_tri_union i (indep_pair off)
  have hit := p.outerFive (insert_subset uo sub) size
    (indep_sub (show G.nbr (insert u W) a ⊆ {u} by
      intro t h
      obtain ⟨d,e⟩ := mem_filter.mp h
      exact mem_singleton.mpr ((mem_insert.mp d).resolve_right
        (fun k => q' _ k (mem_filter.mpr ⟨sub k,e⟩)))) (G.indep_single _))
    (indep_sub (filter_subset_filter _ (insert_subset uo sub)) i)
  have edge := (tri_insert_iff.mp hit).resolve_left thin
  obtain ⟨j',m,k,h,e⟩ := edge
  obtain ⟨jm,uj⟩ := mem_filter.mp m
  obtain ⟨km,uk⟩ := mem_filter.mp h
  have aux : ∀ {t d : ℕ}, t ∈ G.nbr O b → d ∈ ({y,z} : Vertices) →
      G.adj u t → G.adj u d → G.adj t d →
      ∃ w ∈ G.nbr O b, G.adj u w ∧ (G.adj u y ∨ G.adj w z) := by
    intro t d mt md ut ud td
    refine ⟨t,mt,ut,?_⟩
    rw [mem_insert,mem_singleton] at md
    exact md.elim (fun eq => .inl (eq ▸ ud)) (fun eq => .inr (eq ▸ td))
  rcases mem_union.mp jm with t|t <;> rcases mem_union.mp km with d|d
  · exact False.elim (i t d e)
  · exact aux t d uj uk e
  · exact aux d t uk uj (G.symm e)
  · exact False.elim (indep_pair off t d e)

theorem linkedEndpoint (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) : ∃ w ∈ G.nbr O b, G.adj u w ∧ G.adj w z := by
  have ua : u ∈ G.nbr O a := by simp [l]
  have i' := p.noSecondEdge l uv r
  obtain ⟨w,m,e,_⟩ := p.forcedEdge ua r.mx r.mz r.xz r.noX i'
  rcases ((p.crossBudget l uv r).2 ⟨w,mem_filter.mpr ⟨m,e⟩⟩).2 with h|h
  · obtain ⟨t,g,f,d⟩ := p.forcedEdge ua r.mx r.mz r.xz r.noX i'
    exact ⟨t,g,f,d.resolve_left h⟩
  obtain ⟨t,g,f,d⟩ := p.forcedEdge ua r.my r.mz r.yz r.noY i'
  exact ⟨t,g,f,d.resolve_left h⟩

end Pages
end A404254Lean.Graph
