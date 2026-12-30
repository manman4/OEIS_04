import A404254Lean.PathOwners

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

namespace PathSix
variable (p : G.PathSix L f)
include p

theorem jointAtEnd (g : G.SixLink s x L D) (r : ℕ) (h : r ≤ 3)
    (a : G.Sole L D z (f r) (f (r+1))) (b : G.Sole L D w (f (r+1)) (f (r+2))) :
    G.adj z w ∧ G.adj z (f (if r ≤ 1 then 5 else 0)) ∧
      G.adj w (f (if r ≤ 1 then 5 else 0)) := by
  have d := p.pathNe r (r+2) (by omega) (by omega) (by omega)
  obtain ⟨e,t,m,zt,wt,ti,tj,tk,nt,nj,nk⟩ := g.joinedDuty a.flipped b d
  obtain ⟨o,l,rfl⟩ := p.pathIndex m
  have ends : o = 0 ∨ o = 5 := by
    by_contra! ne'
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne'.1
    obtain ⟨deg,u,um,v,vm,uv,a',b'⟩ := p.twoInside g q (by omega)
    exact uv (g.dutyObstruction a.flipped b d m zt wt ti tj tk um vm a' b' deg)
  have j : o ≠ r := fun eq => tj (congrArg f eq)
  have k : o ≠ r+2 := fun eq => tk (congrArg f eq)
  rw [p.adj o l _ (by omega)] at nj nt nk
  have pos : (if r ≤ 1 then 5 else 0) = o := by split <;> omega
  rw [pos]
  exact ⟨e,zt,wt⟩

theorem pathNonedge (g : G.SixLink s x L D)
    (a : G.Sole L D z (f 0) (f 1)) (b : G.Sole L D w (f 1) (f 2))
    (c : G.Sole L D u (f 2) (f 3)) : ¬G.adj z u := by
  obtain ⟨zw,z5,w5⟩ := p.jointAtEnd g 0 (by decide) a b
  obtain ⟨wu,_,u5⟩ := p.jointAtEnd g 1 (by decide) b c
  have nt := (g.base.local_bound (g.lm (p.mem 5 (by decide))).1).1
  intro zu
  exact nt ⟨z,mem_filter.mpr ⟨(g.dm a.outer).1,G.symm z5⟩,
    w,mem_filter.mpr ⟨(g.dm b.outer).1,G.symm w5⟩,
    u,mem_filter.mpr ⟨(g.dm c.outer).1,G.symm u5⟩,zw,zu,wu⟩

end PathSix
end A404254Lean.Graph
