import A404254Lean.RestPath

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

/-- Two differently colored incident edges to the remaining three vertices
use all available degree at u. -/
theorem fullSide (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (xy : G.adj x y)
    (ux : G.adj u x) (uy : G.adj u y)
    (hi : i ∈ I) (iu : G.adj i u) (ix : G.adj i x)
    (hj : j ∈ I) (ju : G.adj j u) (jy : G.adj j y) :
    i ≠ j ∧ ¬G.adj j x ∧ ¬G.adj i y ∧
    (G.nbr s u).card = 6 ∧ G.nbr O u = {v,x,y} := by
  obtain ⟨uo,au⟩ := mem_filter.mp (show u ∈ G.nbr O a by simp [l])
  have vo := (mem_filter.mp (show v ∈ G.nbr O a by simp [l])).1
  obtain ⟨xo,xa⟩ := mem_sdiff.mp m
  obtain ⟨yo,ya⟩ := mem_sdiff.mp n
  have nox := p.forbidMono hj uo xo yo ux uy xy ju
  have noy := p.forbidMono hi uo xo yo ux uy xy iu ix
  have d : i ≠ j := fun h => noy (h.symm ▸ jy)
  refine ⟨d,fun e => nox e jy,noy,?_⟩
  have restSub : ({a,i,j} : Vertices) ⊆ G.nbr (s \ O) u := by
    have no : ∀ t ∈ I, t ∉ O := fun _ h e => disjoint_left.mp p.separate e h
    simp [nbr,insert_subset_iff,p.ha,p.offOuter,p.inGraph hi,p.inGraph hj,
      no i hi,no j hj,G.symm au,G.symm iu,G.symm ju]
  have other := card_le_card restSub
  rw [triple_card (fun e : a = i => p.offPage (e.symm ▸ hi))
    (fun e : a = j => p.offPage (e.symm ▸ hj)) d] at other
  have sub : ({v,x,y} : Vertices) ⊆ G.nbr O u := by
    simp [insert_subset_iff,nbr,vo,xo,yo,uv,ux,uy]
  have va : v ∈ G.nbr O a := by simp [l]
  have vx : v ≠ x := fun e => xa (mem_union_left _ (e ▸ va))
  have vy : v ≠ y := fun e => ya (mem_union_left _ (e ▸ va))
  have c := triple_card vx vy (ne xy)
  have first := card_le_card sub
  have part := deg_split p.offGraph G u
  have limit := (nbr_small (p.offGraph uo) p.g.free p.g.hit).2
  exact ⟨by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem lastSideColor (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (hi : i ∈ I) (iu : G.adj i u) (hj : j ∈ I) (ju : G.adj j u) (d : i ≠ j) :
    G.uniqueColor I v ∧ ∃ c ∈ I, G.adj c v ∧ c ≠ i ∧ c ≠ j ∧ ({c,i,j} : Vertices) = I := by
  obtain ⟨c,h,e⟩ := p.endpoint_color (u:=v) (by simp [l])
  have ci : c ≠ i := fun q => p.sideSeparate l uv h (q.symm ▸ iu) e
  have cj : c ≠ j := fun q => p.sideSeparate l uv h (q.symm ▸ ju) e
  have all : ({c,i,j} : Vertices) = I := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,h,hi,hj]
    · rw [triple_card ci cj d,p.count]
  refine ⟨⟨c,⟨h,e⟩,?_⟩,c,h,e,ci,cj,all⟩
  rintro t ⟨m,q⟩
  rw [← all,mem_insert,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · rfl
  · exact False.elim (p.sideSeparate l uv hi iu q)
  · exact False.elim (p.sideSeparate l uv hj ju q)

theorem sideBound (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : x ≠ z) (yz : y ≠ z)
    (ux : G.paint I u x) (uy : G.paint I u y) :
    G.nbr O u = {v,x,y} ∧ ¬G.adj u z ∧ G.paint I v z ∧ G.uniqueColor I v := by
  obtain ⟨a',i,hi,iu,ix⟩ := ux
  obtain ⟨b',j,hj,ju,jy⟩ := uy
  obtain ⟨d,_,_,_,c⟩ := p.fullSide l uv m n xy a' b' hi iu ix hj ju jy
  have no : ¬G.adj u z := by
    intro e
    have h : z ∈ G.nbr O u := mem_filter.mpr ⟨(mem_sdiff.mp r).1,e⟩
    have vz : z ≠ v := by
      intro k
      exact (mem_sdiff.mp r).2 (mem_union_left _ (by simp [l,k]))
    simp [c,vz,xz.symm,yz.symm] at h
  exact ⟨c,no,p.alonePaint (l.trans (pair_comm ..)) r no,
    (p.lastSideColor l uv hi iu hj ju d).1⟩

theorem oppositeEdge (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) (off : ¬G.adj y z)
    (ux : G.paint I u x) (uy : G.paint I u y) : G.hasEdge (G.nbr O b) := by
  obtain ⟨c,_,_⟩ := p.sideBound l uv m n r xy (ne xz) yz ux uy
  have ua : u ∈ G.nbr O a := by simp [l]
  have va : v ∈ G.nbr O a := by simp [l]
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
  by_contra neg
  have i := indep_no_edge.mpr neg
  have thin := no_tri_union i (indep_pair off)
  have hit := p.outerFive (insert_subset uo sub) size
    (indep_sub (show G.nbr (insert u W) a ⊆ {u} by
      intro t h
      obtain ⟨d,e⟩ := mem_filter.mp h
      exact mem_singleton.mpr ((mem_insert.mp d).resolve_right
        (fun k => q' _ k (mem_filter.mpr ⟨sub k,e⟩)))) (G.indep_single _))
    (indep_sub (filter_subset_filter _ (insert_subset uo sub)) i)
  have edge := (tri_insert_iff.mp hit).resolve_left thin
  apply indep_no_edge.mp _ edge
  apply indep_sub _ (G.indep_single y)
  intro t h
  obtain ⟨tw,ut⟩ := mem_filter.mp h
  have e : t ∈ G.nbr O u := mem_filter.mpr ⟨sub tw,ut⟩
  rw [c,mem_insert,mem_insert,mem_singleton] at e
  rcases e with e|e|e
  · exact False.elim (q' _ tw (e.symm ▸ va))
  · subst t
    have xb : x ∉ G.nbr O b := fun f => (mem_sdiff.mp m).2 (mem_union_right _ f)
    simp [W,xb,ne xy,ne xz] at tw
  · exact mem_singleton.mpr e

end Pages
end A404254Lean.Graph
