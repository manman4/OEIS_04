import A404254Lean.SquareJoint

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b c d : ℕ}

theorem Sole.ownerDiff (h : G.Sole L D z a b) (q : G.Sole L D w c d)
    (ac : a ≠ c) (ad : a ≠ d) : z ≠ w := by
  rintro rfl
  exact not_or.mpr ⟨ac,ad⟩ (q.only h.first h.second h.edge h.one h.two)

theorem SixLink.squareContradiction (g : G.SixLink s x L D)
    (p : G.Sole L D z i j) (h : L \ {i,j} = {a,b,c,d})
    (ac : a ≠ c) (bd : b ≠ d) (A : G.Sole L D u a b) (B : G.Sole L D v b c)
    (C : G.Sole L D w c d) (E : G.Sole L D k d a) : False := by
  have no (l : ℕ) (m : l ∈ ({a,b,c,d} : Vertices)) : i ≠ l := by
    rw [← h] at m
    intro eq
    exact (mem_sdiff.mp m).2 (by simp [eq])
  have ia := no a (by simp)
  have ib := no b (by simp)
  have ic := no c (by simp)
  have id' := no d (by simp)
  obtain ⟨t,mt,ut,vt⟩ := g.squareJoint (i := i) (j := j) A B ac (G.symm E.edge) (by rw [h])
  obtain ⟨q,mq,vq,wq⟩ := g.squareJoint (i := i) (j := j) B C bd (G.symm A.edge)
    (by rw [h]; simp [insert_subset_iff])
  obtain ⟨r,mr,wr,kr⟩ := g.squareJoint (i := i) (j := j) C E ac.symm (G.symm B.edge)
    (by rw [h]; simp [insert_subset_iff])
  have tq := B.soleSideUnique p.edge p.first p.second ib ic mt mq vt vq
  have qr := C.soleSideUnique p.edge p.first p.second ic id' mq mr wq wr
  subst r
  subst q
  have m : t ∈ L := (insert_subset p.first (singleton_subset_iff.mpr p.second)) mt
  exact g.sideOverflow m p mt (mem_filter.mpr ⟨A.outer,G.symm ut⟩)
    (mem_filter.mpr ⟨B.outer,G.symm vt⟩) (mem_filter.mpr ⟨C.outer,G.symm wq⟩)
    (mem_filter.mpr ⟨E.outer,G.symm kr⟩)
    (A.flipped.different B ac) (A.ownerDiff C ac (ne E.edge).symm) (A.different E.flipped bd)
    (B.flipped.different C bd) (B.ownerDiff E bd (ne A.edge).symm) (C.flipped.different E ac.symm)
    (p.ownerDiff A ia ib) (p.ownerDiff B ib ic) (p.ownerDiff C ic id') (p.ownerDiff E id' ia)

theorem SixLink.excludeSquare (g : G.SixLink s x L D) (p : G.Leaves L i j)
    (e : G.adj i j) {f : ℕ → ℕ} (q : G.CycleOrder (L \ {i,j}) 3 f) : False := by
  obtain ⟨a',b',r⟩ := p.squareList e q
  have m (l : ℕ) (h : l ≤ 3) := (mem_sdiff.mp (q.mem l h)).1
  obtain ⟨z,hz⟩ := g.everySole r p.a p.b e
  obtain ⟨u,A⟩ := g.everySole r (m 0 (by decide)) (m 1 (by decide))
    ((q.adj 0 (by decide) 1 (by decide)).mpr (by decide))
  obtain ⟨v,B⟩ := g.everySole r (m 1 (by decide)) (m 2 (by decide))
    ((q.adj 1 (by decide) 2 (by decide)).mpr (by decide))
  obtain ⟨w,C⟩ := g.everySole r (m 2 (by decide)) (m 3 (by decide))
    ((q.adj 2 (by decide) 3 (by decide)).mpr (by decide))
  obtain ⟨k,E⟩ := g.everySole r (m 3 (by decide)) (m 0 (by decide))
    ((q.adj 3 (by decide) 0 (by decide)).mpr (by decide))
  have ac : f 0 ≠ f 2 := fun eq => absurd (q.inj 0 (by decide) 2 (by decide) eq) (by decide)
  have bd : f 1 ≠ f 3 := fun eq => absurd (q.inj 1 (by decide) 3 (by decide) eq) (by decide)
  have h : L \ {i,j} = {f 0,f 1,f 2,f 3} := by
    rw [← q.allV]
    ext l
    simp only [mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨o,ho,rfl⟩
      have d' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
      rcases d' with rfl|rfl|rfl|rfl <;> simp
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  exact g.squareContradiction hz h ac bd A B C E

end A404254Lean.Graph
