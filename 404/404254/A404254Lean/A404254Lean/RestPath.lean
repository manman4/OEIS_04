import A404254Lean.RestTriangle

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem uniqueAcross {w : ℕ} (m : x ∈ G.rest O a b)
    (e : G.nbr (G.nbr O b) x ⊆ {w}) :
    G.paint I x w := by
  have q : ¬G.tri (insert x (G.nbr O b)) := by
    rw [tri_insert_iff]
    have t : ¬G.tri (G.nbr O b) := by
      intro h
      have := tri_size h
      rw [p.swapEnds.sideSize] at this
      omega
    exact not_or.mpr ⟨t,indep_no_edge.mp (indep_sub e (G.indep_single _))⟩
  have n : x ∈ G.rest O b a := by rwa [rest,union_comm]
  obtain ⟨t,h,d,k⟩ := p.swapEnds.fromRest n q
  have eq := mem_singleton.mp (e (mem_filter.mpr ⟨h,d⟩))
  subst t
  exact ⟨d,k⟩

theorem pathShared (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) (off : ¬G.adj y z)
    (ux : G.adj u x) (vx : G.adj v x) (uy : G.adj u y) (vz : G.adj v z) : False := by
  have ua := show u ∈ G.nbr O a by simp [l]
  have va := show v ∈ G.nbr O a by simp [l]
  have xo := (mem_sdiff.mp m).1
  have yo := (mem_sdiff.mp n).1
  have zo := (mem_sdiff.mp r).1
  have uo := (mem_filter.mp ua).1
  have vo := (mem_filter.mp va).1
  have thin := (nbr_small (p.offGraph xo) p.g.free p.g.hit).1
  have h : u ∈ G.nbr s x := mem_filter.mpr ⟨p.offGraph uo,G.symm ux⟩
  have k : v ∈ G.nbr s x := mem_filter.mpr ⟨p.offGraph vo,G.symm vx⟩
  have vy : ¬G.adj v y := fun f => thin
    ⟨u,h,v,k,y,mem_filter.mpr ⟨p.offGraph yo,xy⟩,uv,uy,f⟩
  have uz : ¬G.adj u z := fun f => thin
    ⟨u,h,v,k,z,mem_filter.mpr ⟨p.offGraph zo,xz⟩,uv,f,vz⟩
  obtain ⟨one,w,wb,xw,c⟩ := p.commonOnly l m n r xy xz yz ux vx
  have single : G.nbr (G.nbr O b) x ⊆ {w} := by
    intro t e
    obtain ⟨tb,xt⟩ := mem_filter.mp e
    have tO := (mem_filter.mp tb).1
    have tm : t ∈ G.nbr O x := mem_filter.mpr ⟨tO,xt⟩
    rw [c,mem_insert,mem_union,mem_insert,mem_singleton] at tm
    rcases tm with eq|q|q|q
    · exact mem_singleton.mpr eq
    · exact False.elim (disjoint_left.mp p.sidesApart q tb)
    · exact False.elim ((mem_sdiff.mp n).2 (mem_union_right _ (q ▸ tb)))
    · exact False.elim ((mem_sdiff.mp r).2 (mem_union_right _ (q ▸ tb)))
  obtain ⟨i,hi,ix,iw⟩ := (p.uniqueAcross m single).2
  have iy := (p.centralShares l uv m n r xy xz vx vy uz vz one hi ix).2
  have iz := (p.centralShares (l.trans (pair_comm ..)) (G.symm uv) m r n xz xy ux uz vy uy one hi ix).2
  have ny : y ∈ G.rest O b a := by rwa [rest,union_comm]
  have nz : z ∈ G.rest O b a := by rwa [rest,union_comm]
  have wo := (mem_filter.mp wb).1
  rcases p.swapEnds.nonedgePaint wb ny nz yz off with e|e
  · exact p.forbidMono hi xo wo yo xw xy e.1 ix iw iy
  · exact p.forbidMono hi xo wo zo xw xz e.1 ix iw iz

theorem noPathCenter (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) (off : ¬G.adj y z)
    (ux : G.adj u x) (vx : G.adj v x) : False := by
  have e := p.nonedgePaint (u:=u) (by simp [l]) n r yz off
  have f := p.nonedgePaint (u:=v) (by simp [l]) n r yz off
  rcases e with e|e
  · have vz := (p.sees_rest l r).resolve_left (fun uz => by
      have vo := (mem_filter.mp (show v ∈ G.nbr O a by simp [l])).1
      have uo := (mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1
      have no : ∀ t ∈ G.rest O a b, G.adj x t → G.adj u t → ¬G.adj v t := by
        intro t q xt ut vt
        exact (nbr_small (p.offGraph (mem_sdiff.mp m).1) p.g.free p.g.hit).1
          ⟨u,mem_filter.mpr ⟨p.offGraph uo,G.symm ux⟩,
           v,mem_filter.mpr ⟨p.offGraph vo,G.symm vx⟩,
           t,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp q).1,xt⟩,uv,ut,vt⟩
      exact f.elim (fun g => no y n xy e.1 g.1) (fun g => no z r xz uz g.1))
    exact p.pathShared l uv m n r xy xz yz off ux vx e.1 vz
  · rcases f with f|f
    · exact p.pathShared l uv m r n xz xy yz.symm (fun t => off (G.symm t)) ux vx e.1 f.1
    · have vo := (mem_filter.mp (show v ∈ G.nbr O a by simp [l])).1
      have uo := (mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1
      exact (nbr_small (p.offGraph (mem_sdiff.mp m).1) p.g.free p.g.hit).1
        ⟨u,mem_filter.mpr ⟨p.offGraph uo,G.symm ux⟩,
         v,mem_filter.mpr ⟨p.offGraph vo,G.symm vx⟩,
         z,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp r).1,xz⟩,uv,e.1,f.1⟩

end Pages
end A404254Lean.Graph
