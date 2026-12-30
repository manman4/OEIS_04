import A404254Lean.LoneEdge

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem loneFour (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) (ux : G.adj u x) (uy : G.adj u y) (c : ℕ) :
    ∃ k ∈ I, k ≠ c ∧ G.hasEdge (G.nbr {v,x,y,z} k) := by
  have va : v ∈ G.nbr O a := by simp [l]
  have uo := (mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1
  have dis : ∀ t ∈ G.rest O a b, v ≠ t := fun t h e =>
    (mem_sdiff.mp h).2 (mem_union_left _ (e ▸ va))
  have alt : ¬G.adj v x ∨ ¬G.adj v y := by
    by_contra! h
    exact (nbr_small (p.offGraph uo) p.g.free p.g.hit).1
      ⟨v,mem_filter.mpr ⟨p.offGraph (mem_filter.mp va).1,uv⟩,
       x,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp r.mx).1,ux⟩,
       y,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp r.my).1,uy⟩,h.1,h.2,r.xy⟩
  apply p.otherColor _ _ _ _ c
  · simp [insert_subset_iff,(mem_filter.mp va).1,(mem_sdiff.mp r.mx).1,
      (mem_sdiff.mp r.my).1,(mem_sdiff.mp r.mz).1]
  · apply disjoint_left.mpr
    intro i h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact disjoint_left.mp p.sidesApart va e
    · exact (mem_sdiff.mp r.mx).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp r.my).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp r.mz).2 (mem_union_right _ e)
  · rcases alt with h|h
    · simpa only [insert_union,singleton_union] using no_tri_union (indep_pair h) (indep_pair r.noY)
    rw [insert_comm x y]
    simpa only [insert_union,singleton_union] using no_tri_union (indep_pair h) (indep_pair r.noX)
  · simp [dis _ r.mx,dis _ r.my,dis _ r.mz,ne r.xy,r.xz,r.yz]

theorem isolatedPaint (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) : G.paint I u z := by
  by_contra h
  have ua : u ∈ G.nbr O a := by simp [l]
  obtain ⟨ux,i,hi,iu,ix⟩ := (p.nonedgePaint ua r.mx r.mz r.xz r.noX).resolve_right h
  obtain ⟨uy,j,hj,ju,jy⟩ := (p.nonedgePaint ua r.my r.mz r.yz r.noY).resolve_right h
  obtain ⟨d,noX,noY,_⟩ := p.fullSide l uv r.mx r.my r.xy ux uy hi iu ix hj ju jy
  obtain ⟨one,c,hc,cv,_,_,all⟩ := p.lastSideColor l uv hi iu hj ju d
  obtain ⟨k,m,e,g⟩ := p.loneFour l uv r ux uy c
  have off : ¬G.adj k v := fun f => e (one.equal m f hc cv)
  rw [← all,mem_insert,mem_insert,mem_singleton] at m
  rcases m.resolve_left e with q|q
  · subst k
    apply indep_no_edge.mp _ g
    apply indep_sub _ (indep_pair r.noX)
    intro t u'
    simp only [nbr,mem_filter,mem_insert,mem_singleton] at u' ⊢
    rcases u' with ⟨rfl|rfl|rfl|rfl,f⟩ <;> first | contradiction | simp
  · subst k
    apply indep_no_edge.mp _ g
    apply indep_sub _ (indep_pair r.noY)
    intro t u'
    simp only [nbr,mem_filter,mem_insert,mem_singleton] at u' ⊢
    rcases u' with ⟨rfl|rfl|rfl|rfl,f⟩ <;> first | contradiction | simp

end Pages
end A404254Lean.Graph
