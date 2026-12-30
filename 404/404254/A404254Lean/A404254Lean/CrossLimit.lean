import A404254Lean.IsolatedPaint

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem outerBudget (ua : u ∈ G.nbr O a) :
    (G.nbr O u).card ≤ 4 ∧ (4 ≤ (G.nbr O u).card → G.uniqueColor I u) := by
  obtain ⟨uo,au⟩ := mem_filter.mp ua
  have bound := (nbr_small (p.offGraph uo) p.g.free p.g.hit).2
  have parts := deg_split p.offGraph G u
  obtain ⟨k,h,e⟩ := p.endpoint_color ua
  have sub : ({a,k} : Vertices) ⊆ G.nbr (s \ O) u := by
    have ko : k ∉ O := fun t => disjoint_left.mp p.separate t h
    simp [insert_subset_iff,nbr,p.ha,p.offOuter,G.symm au,p.inGraph h,ko,G.symm e]
  have c := card_le_card sub
  have ak : a ≠ k := fun q => p.offPage (q.symm ▸ h)
  simp [ak] at c
  refine ⟨by omega,fun d => ⟨k,⟨h,e⟩,?_⟩⟩
  rintro j ⟨t,f⟩
  have eq := eq_of_subset_of_card_le sub (by simp [ak]; omega)
  have m : j ∈ G.nbr (s \ O) u := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨p.inGraph t,fun r => disjoint_left.mp p.separate r t⟩,G.symm f⟩
  rw [← eq,mem_insert,mem_singleton] at m
  exact m.resolve_left fun r => p.offPage (r ▸ t)

theorem hitsLoneEdge (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) : G.adj u x ∨ G.adj u y := by
  by_contra! h
  have t := l.trans (pair_comm ..)
  have f := p.alonePaint t r.mx h.1
  have g := p.alonePaint t r.my h.2
  have b' := p.sideBound t (G.symm uv) r.mx r.my r.mz r.xy r.xz r.yz f g
  exact b'.2.1 (p.isolatedPaint t (G.symm uv) r).1

theorem crossBudget (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (r : G.LoneEdge O a b x y z) :
    (G.nbr (G.nbr O b) u).card ≤ 1 ∧
    ((G.nbr (G.nbr O b) u).Nonempty →
      G.uniqueColor I u ∧ (¬G.adj u x ∨ ¬G.adj u y)) := by
  have ua : u ∈ G.nbr O a := by simp [l]
  have va : v ∈ G.nbr O a := by simp [l]
  have uz := (p.isolatedPaint l uv r).1
  have q : ∃ i ∈ G.rest O a b, G.adj u i ∧ i ≠ z := by
    rcases p.hitsLoneEdge l uv r with e|e
    · exact ⟨x,r.mx,e,r.xz⟩
    exact ⟨y,r.my,e,r.yz⟩
  obtain ⟨i,m,ui,iz⟩ := q
  let W := G.nbr (G.nbr O b) u
  let D := G.nbr O u \ W
  have sub : W ⊆ G.nbr O u := filter_subset_filter _ (nbr_subset ..)
  have sz : D.card = (G.nbr O u).card - W.card := card_sdiff_of_subset sub
  have h : ∀ t ∈ G.rest O a b, G.adj u t → t ∈ D ∧ v ≠ t := by
    intro t mt e
    obtain ⟨o,n⟩ := mem_sdiff.mp mt
    exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨o,e⟩,fun w =>
      n (mem_union_right _ (mem_filter.mp w).1)⟩,fun eq => n (mem_union_left _ (eq ▸ va))⟩
  have vd : v ∈ D := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp va).1,uv⟩,
    fun w => disjoint_left.mp p.sidesApart va (mem_filter.mp w).1⟩
  obtain ⟨zd,vz⟩ := h _ r.mz uz
  obtain ⟨id',vi⟩ := h _ m ui
  have c := card_le_card (show ({v,i,z} : Vertices) ⊆ D by simp [insert_subset_iff,vd,id',zd])
  rw [triple_card vi vz iz] at c
  obtain ⟨limit,one⟩ := p.outerBudget ua
  change W.card ≤ 1 ∧ (W.Nonempty → _)
  refine ⟨by omega,?_⟩
  intro w
  have pos := card_pos.mpr w
  refine ⟨one (by omega),?_⟩
  by_contra! bad
  obtain ⟨xd,vx⟩ := h _ r.mx bad.1
  obtain ⟨yd,vy⟩ := h _ r.my bad.2
  have bound := card_le_card (show ({v,x,y,z} : Vertices) ⊆ D by
    simp [insert_subset_iff,vd,xd,yd,zd])
  simp [vx,vy,vz,ne r.xy,r.xz,r.yz] at bound
  omega

end Pages
end A404254Lean.Graph
