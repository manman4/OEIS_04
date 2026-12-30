import A404254Lean.RestColors

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem commonOnly (l : G.nbr O a = {u,v})
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z)
    (ux : G.adj u x) (vx : G.adj v x) :
    G.uniqueColor I x ∧ ∃ w ∈ G.nbr O b, G.adj x w ∧
      G.nbr O x = insert w (G.nbr O a ∪ {y,z}) := by
  have t : x ∈ G.rest O b a := by rwa [rest,union_comm]
  obtain ⟨w,wb,xw⟩ := p.swapEnds.touchesSide t
  have d : Disjoint (G.nbr O a) {y,z} := by
    apply disjoint_left.mpr
    intro i e h
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact (mem_sdiff.mp n).2 (mem_union_left _ e)
    · exact (mem_sdiff.mp r).2 (mem_union_left _ e)
  have wo : w ∉ G.nbr O a ∪ {y,z} := by
    intro e
    rw [mem_union,mem_insert,mem_singleton] at e
    rcases e with h|h|h
    · exact disjoint_left.mp p.sidesApart h wb
    · exact (mem_sdiff.mp n).2 (mem_union_right _ (h ▸ wb))
    · exact (mem_sdiff.mp r).2 (mem_union_right _ (h ▸ wb))
  have sub : insert w (G.nbr O a ∪ {y,z}) ⊆ G.nbr O x := by
    have uo : u ∈ O := (mem_filter.mp (show u ∈ G.nbr O a by simp [l])).1
    have vo : v ∈ O := (mem_filter.mp (show v ∈ G.nbr O a by simp [l])).1
    rw [l]
    simp [insert_subset_iff,nbr,uo,vo,(mem_sdiff.mp n).1,(mem_sdiff.mp r).1,
      (mem_filter.mp wb).1,xw,G.symm ux,G.symm vx,xy,xz]
  have bound := card_le_card sub
  have xo := (mem_sdiff.mp m).1
  have xs := p.offGraph xo
  have bnd := (nbr_small xs p.g.free p.g.hit).2
  have out := disjoint_left.mp p.separate xo
  obtain ⟨i,h,e⟩ := p.g.dominates p.inGraph p.pageInd p.count xs out
  have part := deg_split p.offGraph G x
  have c : (insert w (G.nbr O a ∪ {y,z})).card = 5 := by
    rw [card_insert_of_notMem wo,card_union_of_disjoint d,p.sideSize]
    simp [yz]
  have take : ∀ j ∈ I, G.adj j x → j ∈ G.nbr (s \ O) x :=
    fun j q f => mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨p.inGraph q,fun k => disjoint_left.mp p.separate k q⟩,G.symm f⟩
  have f := take i h (G.symm e)
  have pos := card_pos.mpr (show (G.nbr (s \ O) x).Nonempty from ⟨i,f⟩)
  refine ⟨⟨i,⟨h,G.symm e⟩,?_⟩,w,wb,xw,(eq_of_subset_of_card_le sub (by omega)).symm⟩
  rintro j ⟨q,k⟩
  have one := eq_of_subset_of_card_le (singleton_subset_iff.mpr f)
    (by rw [card_singleton]; omega)
  have jm := take j q k
  rw [← one,mem_singleton] at jm
  exact jm

theorem forkColor (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b)
    (d : x ≠ y) (vA : v ∈ G.nbr O a) (off : ¬G.adj v y)
    (one : G.uniqueColor I x) (hi : i ∈ I) (ix : G.adj i x) : G.adj i v ∨ G.adj i y := by
  obtain ⟨xo,xs⟩ := mem_sdiff.mp m
  obtain ⟨yo,ys⟩ := mem_sdiff.mp n
  have vo := (mem_filter.mp vA).1
  have xv : x ≠ v := fun e => xs (mem_union_left _ (e.symm ▸ vA))
  have yv : y ≠ v := fun e => ys (mem_union_left _ (e.symm ▸ vA))
  have sub : ({x,v,y} : Vertices) ⊆ O := by simp [insert_subset_iff,xo,vo,yo]
  have ds : Disjoint ({x,v,y} : Vertices) (G.nbr O b) := by
    refine disjoint_left.mpr ?_
    intro w u' e
    simp only [mem_insert,mem_singleton] at u'
    rcases u' with rfl|rfl|rfl
    · exact xs (mem_union_right _ e)
    · exact disjoint_left.mp p.sidesApart vA e
    · exact ys (mem_union_right _ e)
  have t : ¬G.tri {x,v,y} := by
    simpa only [singleton_union] using no_tri_union (G.indep_single x) (indep_pair off)
  obtain ⟨j,h⟩ := card_pos.mp ((p.threeFour sub ds t).1 (triple_card xv d yv.symm))
  obtain ⟨q,e⟩ := mem_filter.mp h
  have a' := indep_no_edge.mp (indep_sub (G.nbr_subset {v,y} j) (indep_pair off))
  by_cases jx : G.adj j x
  · rw [nbr,filter_insert,if_pos jx,edge_insert_iff] at e
    obtain ⟨w,k⟩ := e.resolve_left a'
    obtain ⟨u',jw⟩ := mem_filter.mp (mem_filter.mp k).1
    obtain rfl := one.equal hi ix q jx
    rw [mem_insert,mem_singleton] at u'
    rcases u' with rfl|rfl
    · exact .inl jw
    · exact .inr jw
  rw [nbr,filter_insert,if_neg jx] at e
  exact False.elim (a' e)

end Pages
end A404254Lean.Graph
