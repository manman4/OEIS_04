import A404254Lean.PageColors

namespace A404254Lean.Graph.Pages
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b r : ℕ}
variable (p : G.Pages s a b I O)
include p

theorem restEdge : G.hasEdge (O \ (G.nbr O a ∪ G.nbr O b)) := by
  let R := O \ (G.nbr O a ∪ G.nbr O b)
  by_contra h
  have ind : G.indep R := indep_no_edge.mpr h
  have sub : R ⊆ O := sdiff_subset
  have off : Disjoint R (G.nbr O b) :=
    disjoint_left.mpr fun _ m y => (mem_sdiff.mp m).2 (mem_union_right _ y)
  have t : ¬G.tri R := by simpa using no_tri_union ind ind
  have c := (p.threeFour sub off t).1 p.restSize.2.2
  obtain ⟨i,u⟩ := card_pos.mp c
  exact indep_no_edge.mp (indep_sub (nbr_subset ..) ind) (mem_filter.mp u).2

theorem fromRest (m : r ∈ O \ (G.nbr O a ∪ G.nbr O b))
    (f : ¬G.tri (insert r (G.nbr O a))) :
    ∃ x ∈ G.nbr O a, G.adj r x ∧ ∃ i ∈ I, G.adj i r ∧ G.adj i x := by
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  obtain ⟨e,d⟩ := not_or.mp (fun h => v (mem_union.mpr h))
  have t := insert_subset u (G.nbr_subset O a)
  have off : Disjoint (insert r (G.nbr O a)) (G.nbr O b) := by
    exact disjoint_left.mpr fun x h y => (mem_insert.mp h).elim
      (fun eq => d (eq ▸ y)) (fun z => disjoint_left.mp p.sidesApart z y)
  have c := (p.threeFour t off f).1 (by rw [card_insert_of_notMem e,p.sideSize])
  obtain ⟨i,w⟩ := card_pos.mp c
  obtain ⟨q,z⟩ := mem_filter.mp w
  by_cases j : G.adj i r
  · rw [nbr,filter_insert,if_pos j,edge_insert_iff] at z
    obtain ⟨x,y⟩ := z.resolve_left (indep_no_edge.mp (p.sideInd q))
    obtain ⟨l,g⟩ := mem_filter.mp y
    exact ⟨x,(mem_filter.mp l).1,g,i,q,j,(mem_filter.mp l).2⟩
  · rw [nbr,filter_insert,if_neg j] at z
    exact absurd z (indep_no_edge.mp (p.sideInd q))

theorem touchesSide (m : r ∈ O \ (G.nbr O a ∪ G.nbr O b)) :
    ∃ x ∈ G.nbr O a, G.adj r x := by
  by_cases f : G.tri (insert r (G.nbr O a))
  · have t : ¬G.tri (G.nbr O a) := fun e =>
      (nbr_small p.ha p.g.free p.g.hit).1 (tri_mono (filter_subset_filter _ p.offGraph) e)
    obtain ⟨x,h,_⟩ := (tri_insert_iff.mp f).resolve_left t
    exact ⟨x,mem_filter.mp h⟩
  obtain ⟨x,h,e,_⟩ := p.fromRest m f
  exact ⟨x,h,e⟩

theorem crossingColor :
    G.tri (G.nbr O a ∪ G.nbr O b) ∨
    ∃ x ∈ G.nbr O a, ∃ y ∈ G.nbr O b, G.adj x y ∧ ∃ i ∈ I, G.adj i x ∧ G.adj i y := by
  by_cases f : G.tri (G.nbr O a ∪ G.nbr O b)
  · exact .inl f
  right
  have sub := union_subset (G.nbr_subset O a) (G.nbr_subset O b)
  obtain ⟨t,c,d⟩ := p.colorEstimate sub f
  have q := (card_le_b d t).trans_lt (hits_iff.mp p.g.hit)
  rw [p.restSize.2.1] at c
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (G.colors I (G.nbr O a ∪ G.nbr O b)).card by omega)
  obtain ⟨j,x,h,y,k,e⟩ := mem_filter.mp m
  obtain ⟨hx,u⟩ := mem_filter.mp h
  obtain ⟨hy,v⟩ := mem_filter.mp k
  rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with r|r
  · exact False.elim (p.sideInd j (mem_filter.mpr ⟨l,u⟩) (mem_filter.mpr ⟨r,v⟩) e)
  · exact ⟨x,l,y,r,e,i,j,u,v⟩
  · exact ⟨y,r,x,l,G.symm e,i,j,v,u⟩
  · exact False.elim (p.swapEnds.sideInd j (mem_filter.mpr ⟨l,u⟩) (mem_filter.mpr ⟨r,v⟩) e)

end A404254Lean.Graph.Pages
