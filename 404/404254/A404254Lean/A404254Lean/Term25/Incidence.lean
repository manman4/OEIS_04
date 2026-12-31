import A404254Lean.Term25.Five

/-! Intersections forced by independent fours. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I H M t J : Vertices} {x y z v : ℕ}

theorem SeesTwo.three (a : SeesTwo G s) (u : I ⊆ s) (c : I.card = 4) (i : G.indep I)
    (m : x ∈ s) (o : x ∉ I) (q : t ⊆ I) (d : t.card = 3) :
    (G.nbr t x).Nonempty := by
  by_contra e
  have h : G.nbr I x ⊆ I \ t := by
    intro j hj
    obtain ⟨l,r⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨l,fun b => e ⟨j,mem_filter.mpr ⟨b,r⟩⟩⟩
  have l := (a _ u c i _ m o).trans (card_le_card h)
  rw [card_sdiff_of_subset q,c,d] at l
  omega

theorem SeesTwo.single (a : SeesTwo G s) (u : t ⊆ s) (i : G.indep t) (c : t.card = 3) :
    (s.filter fun z => z ∉ t ∧ ¬(G.nbr t z).Nonempty).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨mx,ox,nx⟩ := mem_filter.mp hx
  obtain ⟨my,oy,ny⟩ := mem_filter.mp hy
  have ix := indep_insert (G:=G) (a:=x) i
    (fun j h e => nx ⟨j,mem_filter.mpr ⟨h,e⟩⟩)
  by_contra e
  exact ny (a.three (insert_subset mx u) (by rw [card_insert_of_notMem ox,c]) ix my
    (by simp [Ne.symm e,oy]) (subset_insert ..) c)

theorem SeesTwo.matching (a : SeesTwo G s) (mx : x ∈ s) (my : y ∈ s)
    (xy : x ≠ y) (e : ¬G.adj x y) (mz : z ∈ G.miss s x ∩ G.miss s y) :
    (G.miss (G.miss s x ∩ G.miss s y) z).card ≤ 1 := by
  obtain ⟨p,q⟩ := mem_inter.mp mz
  obtain ⟨m,zx,xz⟩ := mem_filter.mp p
  obtain ⟨_,zy,yz⟩ := mem_filter.mp q
  have sub : ({z,x,y} : Vertices) ⊆ s := by simp [insert_subset_iff,m,mx,my]
  have i : G.indep {z,x,y} := by
    apply indep_insert (indep_pair e)
    intro j hj h
    rcases mem_insert.mp hj with rfl|r
    · exact xz (G.symm h)
    · rw [mem_singleton.mp r] at h
      exact yz (G.symm h)
  refine le_trans (card_le_card ?_) (a.single sub i (triple_card zx zy xy))
  intro w hw
  obtain ⟨k,wz,zw⟩ := mem_filter.mp hw
  obtain ⟨u,r⟩ := mem_inter.mp k
  obtain ⟨mw,wx,xw⟩ := mem_filter.mp u
  obtain ⟨_,wy,yw⟩ := mem_filter.mp r
  refine mem_filter.mpr ⟨mw,by simp [wz,wx,wy],?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨l,h⟩ := mem_filter.mp hj
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl|rfl
  · exact zw (G.symm h)
  · exact xw (G.symm h)
  · exact yw (G.symm h)

theorem SeesTwo.row_meets (a : SeesTwo G s) (m : v ∈ s)
    (j : J ⊆ G.miss s v) (n : J.card = 3) (i : G.indep J)
    (h : x ∈ G.nbr s v) : (G.nbr J x).Nonempty := by
  have q := Subset.trans j (G.miss_subset s v)
  have out : x ∉ insert v J := by
    intro hx
    rcases mem_insert.mp hx with rfl|u
    · exact G.nbr_excludes s _ h
    · exact (mem_filter.mp (j u)).2.2 (mem_filter.mp h).2
  exact a.three (insert_subset m q) (by rw [card_insert_of_notMem (miss_excludes j),n])
    (miss_indep_extend j i) (mem_filter.mp h).1 out (subset_insert ..) n

theorem Bad.no_four_neighbors (b : Bad G s) (m : v ∈ s)
    (j : J ⊆ G.miss s v) (n : J.card = 3) (i : G.indep J) : G.alphaLE (G.nbr s v) 3 := by
  apply alpha_iff.mpr
  rintro ⟨t,h,c,k⟩
  refine b.meet (Subset.trans h (G.nbr_subset s v))
    (insert_subset m (Subset.trans j (G.miss_subset s v))) k (miss_indep_extend j i) c
    (by rw [card_insert_of_notMem (miss_excludes j),n]) ?_
  apply disjoint_left.mpr
  intro z hz e
  rcases mem_insert.mp e with rfl|mj
  · exact G.nbr_excludes s _ (h hz)
  · exact (mem_filter.mp (j mj)).2.2 (mem_filter.mp (h hz)).2

theorem Bad.touch (b : Bad G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (a : I ⊆ s) (c : I.card = 4)
    (k : G.indep I) (o : v ∉ I) : ¬Disjoint (I ∩ G.miss s v) J := by
  intro e
  apply b.meet a (insert_subset m (Subset.trans j (G.miss_subset s v))) k
    (miss_indep_extend j i) c (by rw [card_insert_of_notMem (miss_excludes j),n])
  apply disjoint_left.mpr
  intro z hz r
  rcases mem_insert.mp r with rfl|mj
  · exact o hz
  · exact disjoint_left.mp e (mem_inter.mpr ⟨hz,j mj⟩) mj

theorem SeesTwo.few_missed (a : SeesTwo G s) (m : v ∈ s) (u : I ⊆ s) (i : G.indep I)
    (c : I.card = 4) (o : v ∉ I) : (I ∩ G.miss s v).card ≤ 2 := by
  have d : I ∩ G.miss s v ⊆ I \ G.nbr I v := by
    intro z hz
    obtain ⟨w,t⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨w,fun h => (mem_filter.mp t).2.2 (mem_filter.mp h).2⟩
  have l := card_le_card d
  rw [card_sdiff_of_subset (G.nbr_subset I v)] at l
  have := a _ u c i _ m o
  omega

end A404254Lean.Term25
