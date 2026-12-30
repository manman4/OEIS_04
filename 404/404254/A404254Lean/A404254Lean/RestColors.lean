import A404254Lean.SideEdge

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem endpoint_color (m : u ∈ G.nbr O a) : ∃ i ∈ I, G.adj i u := by
  have h := (mem_filter.mp m).1
  obtain ⟨i,n,e⟩ := p.g.dominates p.inGraph p.pageInd p.count (p.offGraph h)
    (disjoint_left.mp p.separate h)
  exact ⟨i,n,G.symm e⟩

theorem sideSeparate (l : G.nbr O a = {u,v}) (e : G.adj u v)
    (m : i ∈ I) (f : G.adj i u) (h : G.adj i v) : False :=
  p.sideInd m (mem_filter.mpr ⟨by simp [l],f⟩) (mem_filter.mpr ⟨by simp [l],h⟩) e

theorem sees_rest (l : G.nbr O a = {u,v}) (m : x ∈ G.rest O a b) :
    G.adj u x ∨ G.adj v x := by
  obtain ⟨y,q,e⟩ := p.touchesSide m
  rw [l,mem_insert,mem_singleton] at q
  rcases q with rfl|rfl
  · exact .inl (G.symm e)
  · exact .inr (G.symm e)

theorem side_gap (m : u ∈ G.nbr O a) (q : x ∈ G.rest O a b) (r : y ∈ G.rest O a b)
    (d : x ≠ y) (f : ¬G.adj u x) (h : ¬G.adj u y) :
    ∃ i ∈ I, G.adj i x ∧ G.adj i y := by
  obtain ⟨xo,xt⟩ := mem_sdiff.mp q
  obtain ⟨yo,yt⟩ := mem_sdiff.mp r
  have xu : x ≠ u := fun e => xt (mem_union_left _ (e.symm ▸ m))
  have yu : y ≠ u := fun e => yt (mem_union_left _ (e.symm ▸ m))
  apply p.gapColor xo (mem_filter.mp m).1 yo _ xu d yu.symm (fun e => f (G.symm e)) h
  apply disjoint_left.mpr
  intro w n e
  simp only [mem_insert,mem_singleton] at n
  rcases n with rfl|rfl|rfl
  · exact xt (mem_union_right _ e)
  · exact disjoint_left.mp p.sidesApart m e
  · exact yt (mem_union_right _ e)

theorem noStar3 (uO : u ∈ O) (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b)
    (r : z ∈ G.rest O a b) (xy : G.adj x y) (xz : G.adj x z) (yz : G.adj y z)
    (ux : G.adj u x) (uy : G.adj u y) (uz : G.adj u z) : False :=
  (nbr_small (p.offGraph uO) p.g.free p.g.hit).1
    ⟨x,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp m).1,ux⟩,
     y,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp n).1,uy⟩,
     z,mem_filter.mpr ⟨p.offGraph (mem_sdiff.mp r).1,uz⟩,xy,xz,yz⟩

theorem noSingleTriangle (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : G.adj y z)
    (vx : ¬G.adj v x) (vy : ¬G.adj v y) : False := by
  have uO := (mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1
  have ux := (p.alonePaint l m vx).1
  have uy := (p.alonePaint l n vy).1
  have uz := p.noStar3 uO m n r xy xz yz ux uy
  obtain ⟨i,hi,j,hj,d,iu,ix,ju,jy⟩ := p.distinctPaint l m n vx vy xy
  obtain ⟨k,hk,vk,zk⟩ := (p.alonePaint (l.trans (pair_comm ..)) r uz).2
  have ki : k ≠ i := by rintro rfl; exact p.sideSeparate l uv hk iu vk
  have kj : k ≠ j := by rintro rfl; exact p.sideSeparate l uv hk ju vk
  have e : ({k,i,j} : Vertices) = I := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hi,hj,hk]
    · rw [triple_card ki kj d,p.count]
  obtain ⟨t,b',tx,ty⟩ := p.side_gap (u:=v) (by simp [l]) m n (ne xy) vx vy
  rw [← e,mem_insert,mem_insert,mem_singleton] at b'
  rcases b' with rfl|rfl|rfl
  · exact p.forbidMono hk (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 (mem_sdiff.mp r).1
      xy xz yz tx ty zk
  · exact p.forbidMono hi uO (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 ux uy xy iu tx ty
  · exact p.forbidMono hj uO (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 ux uy xy ju tx ty

end Pages
end A404254Lean.Graph
