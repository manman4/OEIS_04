import A404254Lean.CenterPair

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def coveredBy (G : Graph) (x y z i : ℕ) : Prop :=
  (G.adj x y ∧ G.adj x i ∧ G.adj y i) ∨
  (G.adj z i ∧ ((G.adj x z ∧ G.adj x i) ∨ (G.adj y z ∧ G.adj y i)))

theorem edge_on_independent (a : G.indep u) (x z : ℕ) :
    G.hasEdge (G.nbr (insert z u) x) ↔
    ∃ i ∈ u, G.adj x z ∧ G.adj x i ∧ G.adj z i := by
  have off := indep_no_edge.mp (indep_sub (G.nbr_subset u x) a)
  by_cases e : G.adj x z
  · have r : G.nbr (insert z u) x = insert z (G.nbr u x) := by simp [nbr,filter_insert,e]
    rw [r,edge_insert_iff,or_iff_right off]
    simp only [Finset.Nonempty,nbr,mem_filter,e,true_and,and_assoc]
  · rw [center_nbr_off G u e]
    simp [e,off]

theorem covered_triangle (a : G.indep u) (b : ¬(G.adj x y ∧ G.adj x z ∧ G.adj y z)) :
    G.tri (insert x (insert y (insert z u))) ↔ ∃ i ∈ u, G.coveredBy x y z i := by
  have r : ¬G.tri (insert z u) := by
    simpa using no_tri_union (G.indep_single z) a
  rw [pair_triangle,or_iff_right r,edge_on_independent a,edge_on_independent a]
  constructor
  · rintro (⟨i,m,p,q,l⟩|⟨i,m,p,q,l⟩|⟨e,i,h⟩)
    · exact ⟨i,m,.inr ⟨l,.inl ⟨p,q⟩⟩⟩
    · exact ⟨i,m,.inr ⟨l,.inr ⟨p,q⟩⟩⟩
    · obtain ⟨d,f⟩ := mem_inter.mp h
      obtain ⟨m,t⟩ := mem_filter.mp d
      have j := (mem_filter.mp f).2
      rcases mem_insert.mp m with rfl|h'
      · exact absurd ⟨e,t,j⟩ b
      · exact ⟨i,h',.inl ⟨e,t,j⟩⟩
  · rintro ⟨i,m,⟨e,t,j⟩|⟨l,⟨p,q⟩|⟨p,q⟩⟩⟩
    · exact .inr (.inr ⟨e,i,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_insert_of_mem m,t⟩,mem_filter.mpr ⟨mem_insert_of_mem m,j⟩⟩⟩)
    · exact .inl ⟨i,m,p,q,l⟩
    · exact .inr (.inl ⟨i,m,p,q,l⟩)

theorem center_covered (a : G.indep u) (b : ¬(G.adj x y ∧ G.adj x z ∧ G.adj y z))
    (p : ¬G.adj v x) (q : ¬G.adj v y) (r : ¬G.adj v z) :
    G.tri (insert v (insert x (insert y (insert z u)))) ↔ ∃ i ∈ u, G.coveredBy x y z i := by
  rw [tri_insert_iff,center_nbr_off G _ p,center_nbr_off G _ q,center_nbr_off G _ r,
    or_iff_left (indep_no_edge.mp (indep_sub (G.nbr_subset u v) a)),covered_triangle a b]

theorem uncovered_exclusion (h : G.hits s 7) (hv : v ∈ s)
    (hx : x ∈ G.miss s v) (hy : y ∈ G.miss s v) (hz : z ∈ G.miss s v)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (b : ¬(G.adj x y ∧ G.adj x z ∧ G.adj y z)) :
    ¬G.compl.tri ((G.nbr s v).filter fun i => ¬G.coveredBy x y z i) := by
  intro e
  obtain ⟨u,sub,c,a⟩ := indep_triple_iff.mp e
  have m : u ⊆ G.nbr s v := Subset.trans sub (filter_subset ..)
  obtain ⟨i,iv,p⟩ := mem_filter.mp hx
  obtain ⟨j,jv,q⟩ := mem_filter.mp hy
  obtain ⟨k,kv,r⟩ := mem_filter.mp hz
  have x0 : x ∉ u := fun w => p (mem_filter.mp (m w)).2
  have y0 : y ∉ u := fun w => q (mem_filter.mp (m w)).2
  have z0 : z ∉ u := fun w => r (mem_filter.mp (m w)).2
  have v0 : v ∉ u := fun w => G.nbr_excludes s v (m w)
  have l := h _ (insert_subset hv (insert_subset i (insert_subset j (insert_subset k
    (Subset.trans m (G.nbr_subset s v)))))) (by
      rw [card_insert_of_notMem (by simp [iv.symm,jv.symm,kv.symm,v0]),
        card_insert_of_notMem (by simp [xy,xz,x0]),card_insert_of_notMem (by simp [yz,y0]),
        card_insert_of_notMem z0,c])
  obtain ⟨w,mw,d⟩ := (center_covered a b p q r).mp l
  exact (mem_filter.mp (sub mw)).2 d

end A404254Lean.Graph
