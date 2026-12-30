import A404254Lean.NoTwoSides

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}


noncomputable def rest (G : Graph) (O : Vertices) (a b : ℕ) : Vertices :=
  O \ (G.nbr O a ∪ G.nbr O b)

def paint (G : Graph) (I : Vertices) (x y : ℕ) : Prop :=
  G.adj x y ∧ ∃ i ∈ I, G.adj i x ∧ G.adj i y

theorem paint.flip (e : G.paint I x y) : G.paint I y x := by
  obtain ⟨f,i,m,r,t⟩ := e
  exact ⟨G.symm f,i,m,t,r⟩

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem orientSide : ∃ l r, G.Pages s l r I O ∧ G.hasEdge (G.nbr O l) :=
  p.atLeastOneSide.elim (fun e => ⟨a,b,p,e⟩) (fun e => ⟨b,a,p.swapEnds,e⟩)

theorem leftEnds (e : G.hasEdge (G.nbr O a)) :
    ∃ u v, G.nbr O a = {u,v} ∧ G.adj u v := by
  obtain ⟨i,m,j,n,f⟩ := e
  exact ⟨i,j,(eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr n))
    (by simp [p.sideSize,ne f])).symm,f⟩

theorem alonePaint (l : G.nbr O a = {u,v}) (m : x ∈ G.rest O a b)
    (off : ¬G.adj v x) : G.paint I u x := by
  have f : ¬G.tri (insert x (G.nbr O a)) := by
    rw [l,tri_insert_iff]
    have t : ¬G.tri {u,v} := fun e => by
      have b' := tri_size e
      have d := p.sideSize
      rw [l] at d
      omega
    refine not_or.mpr ⟨t,indep_no_edge.mp (indep_sub ?_ (G.indep_single u))⟩
    intro w h
    obtain ⟨r,e⟩ := mem_filter.mp h
    rcases mem_insert.mp r with rfl|r
    · exact mem_singleton_self _
    rw [mem_singleton.mp r] at e
    exact False.elim (off (G.symm e))
  obtain ⟨w,h,e,q⟩ := p.fromRest m f
  rw [l,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact paint.flip ⟨e,q⟩
  exact False.elim (off (G.symm e))

theorem distinctPaint (l : G.nbr O a = {u,v}) (m : x ∈ G.rest O a b)
    (n : y ∈ G.rest O a b) (off : ¬G.adj v x) (off' : ¬G.adj v y) (xy : G.adj x y) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ G.adj i u ∧ G.adj i x ∧ G.adj j u ∧ G.adj j y := by
  obtain ⟨ux,i,hi,iu,ix⟩ := p.alonePaint l m off
  obtain ⟨uy,j,hj,ju,jy⟩ := p.alonePaint l n off'
  have uo := G.nbr_subset O a (show u ∈ G.nbr O a by simp [l])
  refine ⟨i,hi,j,hj,?_,iu,ix,ju,jy⟩
  rintro rfl
  exact p.forbidMono hi uo (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 ux uy xy iu ix jy

theorem nonedgePaint (m : u ∈ G.nbr O a) (n : y ∈ G.rest O a b)
    (t : z ∈ G.rest O a b) (d : y ≠ z) (f : ¬G.adj y z) :
    G.paint I u y ∨ G.paint I u z := by
  have g : u ∈ O := G.nbr_subset _ _ m
  obtain ⟨yo,ys⟩ := mem_sdiff.mp n
  obtain ⟨zo,zs⟩ := mem_sdiff.mp t
  have uy : u ≠ y := fun e => ys (mem_union_left _ (e ▸ m))
  have uz : u ≠ z := fun e => zs (mem_union_left _ (e ▸ m))
  have sub : ({u,y,z} : Vertices) ⊆ O := by simp [insert_subset_iff,g,yo,zo]
  have off : Disjoint ({u,y,z} : Vertices) (G.nbr O b) := by
    apply disjoint_left.mpr
    intro w h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact disjoint_left.mp p.sidesApart m e
    · exact ys (mem_union_right _ e)
    · exact zs (mem_union_right _ e)
  have thin : ¬G.tri {u,y,z} := by
    simpa only [singleton_union] using no_tri_union (G.indep_single u) (indep_pair f)
  obtain ⟨i,h⟩ := card_pos.mp ((p.threeFour sub off thin).1 (triple_card uy uz d))
  obtain ⟨hi,e⟩ := mem_filter.mp h
  have no := indep_no_edge.mp (indep_sub (G.nbr_subset {y,z} i) (indep_pair f))
  by_cases r : G.adj i u
  · rw [nbr,filter_insert,if_pos r,edge_insert_iff] at e
    obtain ⟨w,k⟩ := e.resolve_left no
    obtain ⟨b',uw⟩ := mem_filter.mp k
    obtain ⟨q,iw⟩ := mem_filter.mp b'
    rw [mem_insert,mem_singleton] at q
    rcases q with rfl|rfl
    · exact .inl ⟨uw,i,hi,r,iw⟩
    · exact .inr ⟨uw,i,hi,r,iw⟩
  rw [nbr,filter_insert,if_neg r] at e
  exact False.elim (no e)

end Pages
end A404254Lean.Graph
