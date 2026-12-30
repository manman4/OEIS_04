import A404254Lean.SpareEdge

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

theorem SixLink.excludeSixRing (g : G.SixLink s x L D) {f : ℕ → ℕ}
    (c : G.CycleOrder L 5 f) : False := by
  obtain ⟨d,p⟩ := g.pickEdges c.ringList
  obtain ⟨r,hr,h⟩ := g.oneSpare p
  obtain ⟨o,unique⟩ := g.oneException c.ringList p hr h
  obtain ⟨i,a,b,e,q,s₁,s₂⟩ := oppositeJoints r o
  have chooseSole (k : ℕ) (m : k % 6 ≠ r) (n : k % 6 ≠ o) :
      ∃ z, G.Sole L D z (pos6 f k) (pos6 f (k+1)) := by
    obtain ⟨z,hz,t',_,_⟩ := p.findSix k (h _ (by omega) m)
    have j := unique _ hz (by rw [t']; exact n)
    rw [t',show pos6 f (k % 6) = pos6 f k from (c.posEq _ _).mpr (by omega),
      show next6 f (k % 6) = pos6 f (k+1) from (c.posEq _ _).mpr (by omega)] at j
    exact ⟨z,j⟩
  obtain ⟨z,sz⟩ := chooseSole i a s₁
  obtain ⟨w,sw⟩ := chooseSole (i+1) b s₂
  have diff : pos6 f i ≠ pos6 f (i+2) := by rw [ne_eq,c.posEq]; omega
  obtain ⟨_,t,m,zt,wt,ti,tj,tk,nt,nj,nk⟩ := g.joinedDuty sz.flipped sw diff
  have eq := c.oppositeSix i m ti nj nk nt
  subst t
  obtain ⟨u,hu,du,u₃,u₄⟩ := p.findSix (i+3) (h _ (by omega) e)
  obtain ⟨v,hv,dv,v₄,v₅⟩ := p.findSix (i+4) (h _ (by omega) q)
  have l : G.adj (pos6 f (i+4)) (pos6 f (i+3)) := (c.posAdj _ _).mpr (.inr rfl)
  have y : G.adj (pos6 f (i+4)) (pos6 f (i+5)) := (c.posAdj _ _).mpr (.inl rfl)
  have uv := g.dutyObstruction sz.flipped sw diff m zt wt ti tj tk
    (mem_filter.mpr ⟨hu,G.symm u₄⟩) (mem_filter.mpr ⟨hv,G.symm v₄⟩)
    ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨c.posMem _,l⟩,mem_filter.mpr ⟨c.posMem _,u₃⟩⟩⟩
    ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨c.posMem _,y⟩,mem_filter.mpr ⟨c.posMem _,v₅⟩⟩⟩
    (c.twoAtSix i)
  rw [uv] at du
  omega

end A404254Lean.Graph
