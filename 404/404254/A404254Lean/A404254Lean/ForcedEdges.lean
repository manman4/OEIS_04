import A404254Lean.PathLeaf

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem paintFork (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b)
    (d : x ≠ y) (vA : v ∈ G.nbr O a) (off : ¬G.adj v x) :
    G.paint I y x ∨ G.paint I y v := by
  obtain ⟨xo,xs⟩ := mem_sdiff.mp m
  obtain ⟨yo,ys⟩ := mem_sdiff.mp n
  have vo := (mem_filter.mp vA).1
  have xv : x ≠ v := fun e => xs (mem_union_left _ (e.symm ▸ vA))
  have yv : y ≠ v := fun e => ys (mem_union_left _ (e.symm ▸ vA))
  have sub : ({y,v,x} : Vertices) ⊆ O := by simp [insert_subset_iff,xo,vo,yo]
  have ds : Disjoint ({y,v,x} : Vertices) (G.nbr O b) := by
    refine disjoint_left.mpr ?_
    intro w u' e
    simp only [mem_insert,mem_singleton] at u'
    rcases u' with rfl|rfl|rfl
    · exact ys (mem_union_right _ e)
    · exact disjoint_left.mp p.sidesApart vA e
    · exact xs (mem_union_right _ e)
  have t : ¬G.tri {y,v,x} := by
    simpa only [singleton_union] using no_tri_union (G.indep_single y) (indep_pair off)
  obtain ⟨j,h⟩ := card_pos.mp ((p.threeFour sub ds t).1 (triple_card yv d.symm xv.symm))
  obtain ⟨q,e⟩ := mem_filter.mp h
  have a' := indep_no_edge.mp (indep_sub (G.nbr_subset {v,x} j) (indep_pair off))
  by_cases jy : G.adj j y
  · rw [nbr,filter_insert,if_pos jy,edge_insert_iff] at e
    obtain ⟨w,k⟩ := e.resolve_left a'
    obtain ⟨u',jw⟩ := mem_filter.mp (mem_filter.mp k).1
    have yw := (mem_filter.mp k).2
    rw [mem_insert,mem_singleton] at u'
    rcases u' with rfl|rfl
    · exact .inr ⟨yw,j,q,jy,jw⟩
    · exact .inl ⟨yw,j,q,jy,jw⟩
  rw [nbr,filter_insert,if_neg jy] at e
  exact False.elim (a' e)

theorem secondPaint (w : G.PathFrame I O a b x u v y z) (c : ℕ) :
    ∃ i ∈ I, i ≠ c ∧ G.hasEdge (G.nbr ({v,x} ∪ {y,z}) i) := by
  have va : v ∈ G.nbr O a := by simp [w.left]
  have vx : v ≠ x := fun h => (mem_sdiff.mp w.mx).2 (mem_union_left _ (h ▸ va))
  have vy : v ≠ y := fun h => (mem_sdiff.mp w.my).2 (mem_union_left _ (h ▸ va))
  have vz : v ≠ z := fun h => (mem_sdiff.mp w.mz).2 (mem_union_left _ (h ▸ va))
  apply p.otherColor _ _ (no_tri_union (indep_pair w.vx) (indep_pair w.off)) _ c
  · simp [insert_subset_iff,(mem_filter.mp va).1,(mem_sdiff.mp w.mx).1,
      (mem_sdiff.mp w.my).1,(mem_sdiff.mp w.mz).1]
  · refine disjoint_left.mpr ?_
    intro t h e
    simp only [mem_union,mem_insert,mem_singleton] at h
    rcases h with (rfl|rfl)|(rfl|rfl)
    · exact disjoint_left.mp p.sidesApart va e
    · exact (mem_sdiff.mp w.mx).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp w.my).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp w.mz).2 (mem_union_right _ e)
  · have h : Disjoint ({v,x} : Vertices) {y,z} := by
      simp [disjoint_left,vy,vz,ne w.xy,ne w.xz]
    rw [card_union_of_disjoint h]
    simp [vx,w.diff]

theorem pathForced (f : G.PathFrame I O a b x u v y z) {c d e : ℕ}
    (all : ({c,d,e} : Vertices) = I) (cv : G.adj c v) (ex : ¬G.adj e x) (dy : ¬G.adj d y) :
    G.adj c y ∧ G.adj d z := by
  have one := (p.frameBounds f).2.2.2.1
  have hc : c ∈ I := by rw [← all]; simp
  have va : v ∈ G.nbr O a := by simp [f.left]
  constructor
  · rcases p.paintFork f.mx f.my (ne f.xy) va f.vx with h|h
    · obtain ⟨_,j,m,jy,jx⟩ := h
      rw [← all,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact jy
      · exact False.elim (dy jy)
      exact False.elim (ex jx)
    obtain ⟨_,j,m,jy,jv⟩ := h
    exact (one.equal m jv hc cv) ▸ jy
  obtain ⟨i,hi,no,h⟩ := p.secondPaint f c
  have iv : ¬G.adj i v := fun g => no (one.equal hi g hc cv)
  rw [← all,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi.resolve_left no with q|q
  · subst i
    by_contra dz
    apply indep_no_edge.mp _ h
    apply indep_sub _ (G.indep_single x)
    intro j m
    obtain ⟨s',k⟩ := mem_filter.mp m
    simp only [mem_union,mem_insert,mem_singleton] at s'
    rcases s' with (rfl|rfl)|(rfl|rfl)
    · exact False.elim (iv k)
    · exact mem_singleton_self _
    · exact False.elim (dy k)
    exact False.elim (dz k)
  subst i
  exfalso
  apply indep_no_edge.mp _ h
  apply indep_sub _ (indep_pair f.off)
  intro j m
  obtain ⟨s',k⟩ := mem_filter.mp m
  rcases mem_union.mp s' with l|l
  · rw [mem_insert,mem_singleton] at l
    exact False.elim (l.elim (fun t => iv (t ▸ k)) (fun t => ex (t ▸ k)))
  exact l

theorem leafAcross (f : G.PathFrame I O a b x u v y z)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (iy : G.adj i y) (jy : G.adj j y) :
    ∃ w ∈ G.nbr O b, G.paint I y w ∧ ∀ r ∈ G.nbr O b, G.adj y r → r = w := by
  have ua : u ∈ G.nbr O a := by simp [f.left]
  have va : v ∈ G.nbr O a := by simp [f.left]
  have ux : u ≠ x := ne f.ux.1
  have vx : v ≠ x := fun t => (mem_sdiff.mp f.mx).2 (mem_union_left _ (t ▸ va))
  apply p.acrossLimit f.my (triple_card (ne f.edge) ux vx) _ _ hi hj ij iy jy
  · simp [insert_subset_iff,nbr,(mem_filter.mp ua).1,(mem_filter.mp va).1,
      (mem_sdiff.mp f.mx).1,G.symm f.uy.1,G.symm (p.leafBoth f),G.symm f.xy]
  · refine disjoint_left.mpr ?_
    intro t h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact disjoint_left.mp p.sidesApart ua e
    · exact disjoint_left.mp p.sidesApart va e
    · exact (mem_sdiff.mp f.mx).2 (mem_union_right _ e)

end Pages
end A404254Lean.Graph
