import A404254Lean.CrossLimit

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem endpointFacts (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) {t : ℕ} (h : t ∈ G.nbr O a) :
    G.paint I t z ∧ (G.nbr (G.nbr O b) t).card ≤ 1 ∧
    ((G.nbr (G.nbr O b) t).Nonempty → G.uniqueColor I t) := by
  rw [l,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · have q := p.crossBudget l uv r
    exact ⟨p.isolatedPaint l uv r,q.1,fun w => (q.2 w).1⟩
  have m := l.trans (pair_comm ..)
  have q := p.crossBudget m (G.symm uv) r
  exact ⟨p.isolatedPaint m (G.symm uv) r,q.1,fun w => (q.2 w).1⟩

theorem noFullSides (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) (allB : ∀ w ∈ G.nbr O b, G.adj w z) : False := by
  have zo := (mem_sdiff.mp r.mz).1
  have sub : G.nbr O a ∪ G.nbr O b ⊆ G.nbr s z := by
    intro t h
    apply mem_filter.mpr
    rcases mem_union.mp h with e|e
    · exact ⟨p.offGraph (mem_filter.mp e).1,G.symm (p.endpointFacts l uv r e).1.1⟩
    exact ⟨p.offGraph (mem_filter.mp e).1,G.symm (allB _ e)⟩
  have nt := (nbr_small (p.offGraph zo) p.g.free p.g.hit).1
  obtain ⟨t,ta,w,wb,tw,i',hi,it,iw⟩ :=
    p.crossingColor.resolve_left (fun tri => nt (tri_mono sub tri))
  obtain ⟨⟨tz,j',hj,jt,jz⟩,_,one⟩ := p.endpointFacts l uv r ta
  have eq := (one ⟨w,mem_filter.mpr ⟨wb,tw⟩⟩).equal hi it hj jt
  subst j'
  exact p.forbidMono hi (mem_filter.mp ta).1 (mem_filter.mp wb).1 zo tw tz (allB _ wb) it iw jz

theorem noSecondEdge (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) : G.indep (G.nbr O b) := by
  apply indep_no_edge.mpr
  intro e
  obtain ⟨i',j',m,d⟩ := p.swapEnds.leftEnds e
  exact p.noFullSides l uv r fun _ h => (p.swapEnds.endpointFacts m d r.revSides h).1.1

end Pages
end A404254Lean.Graph
