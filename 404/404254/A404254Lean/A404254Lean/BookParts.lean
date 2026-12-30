import A404254Lean.Book

namespace A404254Lean.Graph
open Finset
open scoped Classical
noncomputable section
variable {G : Graph} {s I O : Vertices} {a b i : ℕ}

/-- The pages I are the three common neighbors of adjacent a,b.
O is the seven vertices off the book. -/
structure Pages (G : Graph) (s : Vertices) (a b : ℕ) (I O : Vertices) : Prop where
  g : G.Twelve s
  ha : a ∈ s
  hb : b ∈ s
  ab : G.adj a b
  common : I = G.nbr s a ∩ G.nbr s b
  count : I.card = 3
  outside : O = s \ insert a (insert b I)

theorem pages_of_edge (g : G.Twelve s) (ha : a ∈ s) (hb : b ∈ s) (ab : G.adj a b)
    (m : 3 ≤ (G.nbr s a ∩ G.nbr s b).card) : ∃ I O, G.Pages s a b I O :=
  ⟨_,_,g,ha,hb,ab,rfl,(g.three_neighbors ha hb ab m).2,rfl⟩

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem swapEnds : G.Pages s b a I O :=
  ⟨p.g,p.hb,p.ha,G.symm p.ab,p.common.trans (inter_comm ..),p.count,
    by rw [p.outside,insert_comm a]⟩

theorem inLeft (h : i ∈ I) : i ∈ G.nbr s a :=
  (mem_inter.mp (p.common ▸ h : i ∈ G.nbr s a ∩ G.nbr s b)).1

theorem inRight (h : i ∈ I) : i ∈ G.nbr s b := p.swapEnds.inLeft h

theorem inGraph : I ⊆ s := fun _ h => (mem_filter.mp (p.inLeft h)).1

theorem offGraph : O ⊆ s := p.outside ▸ sdiff_subset

theorem pageInd : G.indep I := by
  have c := p.count
  rw [p.common] at c ⊢
  exact (p.g.three_neighbors p.ha p.hb p.ab c.ge).1

theorem offPage : a ∉ I := fun e => G.nbr_excludes _ _ (p.inLeft e)

theorem offOuter : a ∉ O := by rw [p.outside]; simp

theorem separate : Disjoint O I := by
  rw [p.outside]
  exact disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 (by simp [e])

theorem outerSize : O.card = 7 := by
  rw [p.outside,card_sdiff_of_subset (insert_subset p.ha (insert_subset p.hb p.inGraph)),
    card_insert_of_notMem (by simp [ne p.ab,p.offPage]),
    card_insert_of_notMem p.swapEnds.offPage,p.count,p.g.size]

theorem sideSize : (G.nbr O a).card = 2 := by
  have e : G.nbr s a = insert b (I ∪ G.nbr O a) := by
    ext x
    by_cases t : x ∈ I
    · simp [p.inLeft t,t]
    by_cases z : x = b
    · subst x; simp [nbr,p.hb,p.ab]
    by_cases u : x = a
    · subst x; simp [nbr,G.loop,t,z]
    simp [nbr,p.outside,t,z,u]
  have c := p.count
  rw [p.common] at c
  have d := (p.g.endpoints p.ha p.hb p.ab c.ge).1
  have r : b ∉ I ∪ G.nbr O a := by
    simp [nbr,p.swapEnds.offPage,p.swapEnds.offOuter]
  rw [e,card_insert_of_notMem r,card_union_of_disjoint
    (p.separate.symm.mono_right (G.nbr_subset O a)),p.count] at d
  omega

theorem sidesApart : Disjoint (G.nbr O a) (G.nbr O b) := by
  refine disjoint_left.mpr fun x u v => ?_
  obtain ⟨h,r⟩ := mem_filter.mp u
  apply disjoint_left.mp p.separate h
  rw [p.common]
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨p.offGraph h,r⟩,
    mem_filter.mpr ⟨p.offGraph h,(mem_filter.mp v).2⟩⟩

theorem restSize :
    let U := G.nbr O a ∪ G.nbr O b
    O = U ∪ (O \ U) ∧ U.card = 4 ∧ (O \ U).card = 3 := by
  intro U
  have sub : U ⊆ O := union_subset (nbr_subset ..) (nbr_subset ..)
  have c : U.card = 4 := by
    unfold U
    rw [card_union_of_disjoint p.sidesApart,p.sideSize,p.swapEnds.sideSize]
  exact ⟨(union_sdiff_of_subset sub).symm,c,by rw [card_sdiff_of_subset sub,p.outerSize,c]⟩

theorem colorLimit (h : i ∈ I) : (G.nbr O i).card ≤ 4 := by
  have u := (nbr_small (p.inGraph h) p.g.free p.g.hit).2
  have t : insert a (insert b (G.nbr O i)) ⊆ G.nbr s i :=
    insert_subset (mem_filter.mpr ⟨p.ha,G.symm (mem_filter.mp (p.inLeft h)).2⟩)
      (insert_subset (mem_filter.mpr ⟨p.hb,G.symm (mem_filter.mp (p.inRight h)).2⟩)
        (filter_subset_filter _ p.offGraph))
  have d := card_le_card t
  rw [card_insert_of_notMem (by simp [ne p.ab,nbr,p.offOuter]),
    card_insert_of_notMem (by simp [nbr,p.swapEnds.offOuter])] at d
  omega

theorem noMono (h : i ∈ I) : ¬G.tri (G.nbr O i) :=
  fun e => (nbr_small (p.inGraph h) p.g.free p.g.hit).1
    (tri_mono (filter_subset_filter _ p.offGraph) e)

theorem sideInd (h : i ∈ I) : G.indep (G.nbr (G.nbr O a) i) :=
  indep_sub (filter_subset_filter _ (filter_subset_filter _ p.offGraph))
    (indep_nbr (nbr_small p.ha p.g.free p.g.hit).1 (p.inLeft h))

end Pages
end
end A404254Lean.Graph
