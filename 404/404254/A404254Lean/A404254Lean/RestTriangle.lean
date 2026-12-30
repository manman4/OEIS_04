import A404254Lean.CentralColor

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem missedInTriangle (uO : u ∈ O) (t : G.tri (G.rest O a b)) :
    ∃ x ∈ G.rest O a b, ¬G.adj u x := by
  by_contra! c
  obtain ⟨x,m,y,n,z,r,xy,xz,yz⟩ := t
  exact p.noStar3 uO m n r xy xz yz (c x m) (c y n) (c z r)

theorem triangleForces (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (t : G.tri (G.rest O a b)) :
    ∃ x ∈ G.rest O a b, ∃ y ∈ G.rest O a b, ∃ z ∈ G.rest O a b,
      G.adj x y ∧ G.adj x z ∧ G.adj y z ∧ G.adj u x ∧ G.adj v x ∧
      G.adj u y ∧ ¬G.adj v y ∧ ¬G.adj u z ∧ G.adj v z := by
  obtain ⟨y,n,vy⟩ := p.missedInTriangle
    ((mem_filter.mp (show v ∈ G.nbr O a by simp [l])).1) t
  obtain ⟨z,r,uz⟩ := p.missedInTriangle
    ((mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1) t
  have uy := (p.sees_rest l n).resolve_right vy
  have vz := (p.sees_rest l r).resolve_left uz
  have d : y ≠ z := fun e => uz (e ▸ uy)
  have sz : (G.rest O a b).card = 3 := p.restSize.2.2
  have sub : ({y,z} : Vertices) ⊆ G.rest O a b := by simp [insert_subset_iff,n,r]
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < (G.rest O a b \ {y,z}).card by
    rw [card_sdiff_of_subset sub,sz]; simp [d])
  obtain ⟨m,e⟩ := mem_sdiff.mp h
  simp only [mem_insert,mem_singleton,not_or] at e
  obtain ⟨U,su,c,k⟩ := triangle_clique t
  have eq := eq_of_subset_of_card_le su (by omega)
  rw [eq] at k
  have xy := k m n e.1
  have xz := k m r e.2
  have yz := k n r d
  exact ⟨x,m,y,n,z,r,xy,xz,yz,
    Classical.byContradiction (fun f => p.noSingleTriangle (l.trans (pair_comm ..))
      (G.symm uv) m r n xz xy (G.symm yz) f uz),
    Classical.byContradiction (fun f => p.noSingleTriangle l uv m n r xy xz yz f vy),
    uy,vy,uz,vz⟩

/-- The color on the common vertex must also occur on the neighbor
that sees just u. Otherwise it would occur on v, which is impossible
when the same argument is applied on the other side. -/
theorem centralShares (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (vx : G.adj v x)
    (vy : ¬G.adj v y) (uz : ¬G.adj u z) (vz : G.adj v z)
    (one : G.uniqueColor I x) (hi : i ∈ I) (ix : G.adj i x) :
    ¬G.adj i v ∧ G.adj i y := by
  have no : ¬G.adj i v := by
    intro iv
    obtain h|h := p.forkColor m r (ne xz) (v:=u) (by simp [l]) uz one hi ix
    · exact p.sideSeparate l uv hi h iv
    exact p.forbidMono hi (mem_sdiff.mp m).1 (mem_filter.mp
      (show v ∈ G.nbr O a by simp [l])).1 (mem_sdiff.mp r).1 (G.symm vx) xz vz ix iv h
  exact ⟨no,(p.forkColor m n (ne xy) (v:=v) (by simp [l]) vy one hi ix).resolve_left no⟩

theorem restThin (l : G.nbr O a = {u,v}) (uv : G.adj u v) : ¬G.tri (G.rest O a b) := by
  intro t
  obtain ⟨x,m,y,n,z,r,xy,xz,yz,ux,vx,uy,vy,uz,vz⟩ := p.triangleForces l uv t
  have one := (p.commonOnly l m n r xy xz (ne yz) ux vx).1
  obtain ⟨i,⟨hi,ix⟩⟩ := ExistsUnique.exists one
  have iy := p.centralShares l uv m n r xy xz vx vy uz vz one hi ix
  have iz := p.centralShares (l.trans (pair_comm ..)) (G.symm uv) m r n xz xy ux uz vy uy one hi ix
  exact p.forbidMono hi (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 (mem_sdiff.mp r).1 xy xz yz ix iy.2 iz.2

end Pages
end A404254Lean.Graph
