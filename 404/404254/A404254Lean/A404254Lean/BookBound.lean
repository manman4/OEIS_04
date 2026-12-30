import A404254Lean.OffSide

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem noLoneEdge (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) : False := by
  obtain ⟨w,m,uw,wz⟩ := p.linkedEndpoint l uv r
  have l' := l.trans (pair_comm ..)
  obtain ⟨t,h,vt,tz⟩ := p.linkedEndpoint l' (G.symm uv) r
  have wt : w ≠ t := by
    rintro rfl
    have ua : u ∈ G.nbr O a := by simp [l]
    have va : v ∈ G.nbr O a := by simp [l]
    have nt := (nbr_small (p.offGraph (mem_sdiff.mp r.mz).1) p.g.free p.g.hit).1
    have sees : ∀ d ∈ G.nbr O a, d ∈ G.nbr s z := fun _ e =>
      mem_filter.mpr ⟨p.offGraph (mem_filter.mp e).1,G.symm (p.endpointFacts l uv r e).1.1⟩
    exact nt ⟨u,sees _ ua,v,sees _ va,w,
      mem_filter.mpr ⟨p.offGraph (mem_filter.mp m).1,G.symm wz⟩,uv,uw,vt⟩
  have eq := eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr h))
    (by simp [p.swapEnds.sideSize,wt])
  apply p.noFullSides l uv r
  intro d e
  rw [← eq,mem_insert,mem_singleton] at e
  exact e.elim (fun k => k.symm ▸ wz) (fun k => k.symm ▸ tz)

theorem impossible : False := by
  obtain ⟨a',b',q,h⟩ := p.orientSide
  obtain ⟨u',v',l,e⟩ := q.leftEnds h
  obtain ⟨x',y',z',r,_⟩ := q.lastShape l e
  exact q.noLoneEdge l e r

end Pages

theorem Twelve.book_bound (g : G.Twelve s) (ha : a ∈ s) (hb : b ∈ s)
    (ab : G.adj a b) : (G.nbr s a ∩ G.nbr s b).card ≤ 2 := by
  by_contra! h
  obtain ⟨I',O',q⟩ := pages_of_edge g ha hb ab h
  exact q.impossible

end A404254Lean.Graph
