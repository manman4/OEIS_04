import A404254Lean.Ramsey

/-! In a hypothetical ten-point counterexample, two walks of length
two starting at the same vertex end in a clique of the original graph. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s : Vertices} {v p x y q : ℕ}

theorem ten_complement (hs : 10 ≤ s.card) (hf : G.free s 5) (h : G.hits s 5) :
    ¬G.compl.tri s ∧ G.compl.alphaLE s 4 := by
  refine ⟨free_three_iff.mp (compl_free (k:=2) ?_), compl_alpha hf⟩
  apply alpha_iff.mpr
  rintro ⟨u,hu,cu,i⟩
  obtain ⟨a,ha,b,hb,ab,e⟩ := exists_nonedge (free_sub (sdiff_subset (s:=s) (t:=u)) hf)
    (by rw [card_sdiff_of_subset hu]; omega)
  have sub : ({a,b} : Vertices) ⊆ s \ u := by simp [insert_subset_iff,ha,hb]
  have bnd := union_bound (Subset.trans sub sdiff_subset) hu
    (disjoint_of_subset_left sub sdiff_disjoint) (indep_pair e) i
  simp [ab] at bnd
  have := hits_iff.mp h
  omega

theorem pentagon_no_tri (a : G.compl.adj v p) (b : G.compl.adj p x)
    (c : G.compl.adj x y) (d : G.compl.adj y q) (e : G.compl.adj q v) :
    ¬G.tri {v,p,x,y,q} := by
  rintro ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩
  simp only [mem_insert,mem_singleton] at hi hj hk
  have ni := ne ij
  have nj := ne ik
  have nk := ne jk
  have av := a.2
  have bv := b.2
  have cv := c.2
  have dv := d.2
  have ev := e.2
  have ji := G.symm ij
  have ki := G.symm ik
  have kj := G.symm jk
  grind

theorem no_pentagon (t : ¬G.compl.tri s) (h : G.hits s 5)
    (hv : v ∈ s) (hp : p ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hq : q ∈ s)
    (a : G.compl.adj v p) (b : G.compl.adj p x) (c : G.compl.adj x y)
    (d : G.compl.adj y q) (e : G.compl.adj q v) : False := by
  have vx : v ≠ x := by
    rintro rfl
    exact t ⟨v,hv,y,hy,q,hq,c,G.compl.symm e,d⟩
  have py : p ≠ y := by
    rintro rfl
    exact t ⟨p,hp,q,hq,v,hv,d,G.compl.symm a,e⟩
  have xq : x ≠ q := by
    rintro rfl
    exact t ⟨x,hx,v,hv,p,hp,e,G.compl.symm b,a⟩
  have vy : v ≠ y := by
    rintro rfl
    exact t ⟨v,hv,p,hp,x,hx,a,G.compl.symm c,b⟩
  have pq : p ≠ q := by
    rintro rfl
    exact t ⟨p,hp,x,hx,y,hy,b,G.compl.symm d,c⟩
  exact pentagon_no_tri a b c d e (h _ (by simp [insert_subset_iff,hv,hp,hx,hy,hq])
    (by simp [ne a,ne b,ne c,ne d,(ne e).symm,vx,py,xq,vy,pq]))

noncomputable def twoSteps (T : Graph) (s : Vertices) (v : ℕ) :=
  s.filter fun x => ∃ p ∈ T.nbr s v, T.adj p x

theorem independent_twoSteps (t : ¬G.compl.tri s) (h : G.hits s 5) (hv : v ∈ s) :
    G.compl.indep (G.compl.twoSteps s v) := by
  intro x hx y hy e
  obtain ⟨sx,p,hp,b⟩ := mem_filter.mp hx
  obtain ⟨sy,q,hq,d⟩ := mem_filter.mp hy
  obtain ⟨sp,a⟩ := mem_filter.mp hp
  obtain ⟨sq,f⟩ := mem_filter.mp hq
  exact no_pentagon t h hv sp sx sy sq a b e (G.compl.symm d) (G.compl.symm f)

theorem twoSteps_size (t : ¬G.compl.tri s) (h : G.hits s 5) (hv : v ∈ s)
    (a : G.compl.alphaLE s 4) :
    (G.compl.nbr s v).card ≤ 4 ∧ ((G.compl.twoSteps s v).erase v).card ≤ 3 := by
  refine ⟨a _ (nbr_subset ..) (indep_nbr t hv),?_⟩
  have z := a _ (show G.compl.twoSteps s v ⊆ s from filter_subset ..)
    (independent_twoSteps t h hv)
  by_cases e : v ∈ G.compl.twoSteps s v
  · have := card_erase_add_one e
    omega
  have z' : G.compl.twoSteps s v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,p,hp,_⟩ := mem_filter.mp hx
    exact e (mem_filter.mpr ⟨hv,p,hp,G.compl.symm (mem_filter.mp hp).2⟩)
  simp [z']

end A404254Lean.Graph
