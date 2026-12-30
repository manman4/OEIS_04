import A404254Lean.Saturated

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

structure PathFrame (G : Graph) (I O : Vertices) (a b x u v y z : ℕ) : Prop where
  left : G.nbr O a = {u,v}
  edge : G.adj u v
  mx : x ∈ G.rest O a b
  my : y ∈ G.rest O a b
  mz : z ∈ G.rest O a b
  xy : G.adj x y
  xz : G.adj x z
  diff : y ≠ z
  off : ¬G.adj y z
  ux : G.paint I u x
  uy : G.paint I u y
  vx : ¬G.adj v x

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem chooseLeaf (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) (off : ¬G.adj y z)
    (vx : ¬G.adj v x) : ∃ Y Z, G.PathFrame I O a b x u v Y Z := by
  have ux := p.alonePaint l m vx
  rcases p.nonedgePaint (u:=u) (by simp [l]) n r yz off with e|e
  · exact ⟨y,z,l,uv,m,n,r,xy,xz,yz,off,ux,e,vx⟩
  · exact ⟨z,y,l,uv,m,r,n,xz,xy,yz.symm,fun t => off (G.symm t),ux,e,vx⟩

theorem path_normal (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) (off : ¬G.adj y z) :
    ∃ U V Y Z, G.PathFrame I O a b x U V Y Z := by
  by_cases h : G.adj u x
  · exact ⟨u,v,p.chooseLeaf l uv m n r xy xz yz off (p.noPathCenter l uv m n r xy xz yz off h)⟩
  exact ⟨v,u,p.chooseLeaf (l.trans (pair_comm ..)) (G.symm uv) m n r xy xz yz off h⟩

theorem frameBounds (w : G.PathFrame I O a b x u v y z) :
    G.nbr O u = {v,x,y} ∧ ¬G.adj u z ∧ G.paint I v z ∧ G.uniqueColor I v ∧
      G.hasEdge (G.nbr O b) := by
  obtain ⟨q,f,e,r⟩ := p.sideBound w.left w.edge w.mx w.my w.mz w.xy (ne w.xz) w.diff w.ux w.uy
  exact ⟨q,f,e,r,p.oppositeEdge w.left w.edge w.mx w.my w.mz w.xy w.xz w.diff w.off w.ux w.uy⟩

theorem framePalette (w : G.PathFrame I O a b x u v y z) :
    ∃ c d e, ({c,d,e} : Vertices) = I ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      G.adj c v ∧ G.adj c z ∧ G.adj d u ∧ G.adj d x ∧ G.adj e u ∧ G.adj e y ∧
      ¬G.adj e x ∧ ¬G.adj d y := by
  obtain ⟨d,hd,du,dx⟩ := w.ux.2
  obtain ⟨e,he,eu,ey⟩ := w.uy.2
  obtain ⟨de,a',b',_⟩ := p.fullSide w.left w.edge w.mx w.my w.xy w.ux.1 w.uy.1 hd du dx he eu ey
  obtain ⟨one,c,hc,cv,cd,ce,t⟩ := p.lastSideColor w.left w.edge hd du he eu de
  obtain ⟨i,h,iv,iz⟩ := (p.frameBounds w).2.2.1.2
  obtain rfl := one.equal hc cv h iv
  exact ⟨c,d,e,t,cd,ce,de,cv,iz,du,dx,eu,ey,a',b'⟩

end Pages
end A404254Lean.Graph
