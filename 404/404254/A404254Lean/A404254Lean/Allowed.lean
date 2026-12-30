import A404254Lean.CoveredTriple

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

/-- Pair tests after passing the table for the original neighbourhood.
The independent-triple test is a redundant but sound early exit. -/
def allowed (G : Graph) (s : Vertices) (v x y : ℕ) : Prop :=
  (G.adj x y → ¬G.tri (G.nbr s x ∩ G.nbr s y)) ∧
  (¬G.adj x y → ¬G.compl.hasEdge (s \ (G.nbr s x ∪ G.nbr s y)) ∧
    ∀ z ∈ s \ G.nbr s v, G.adj x z ∨ G.adj y z) ∧
  (∀ z ∈ s \ G.nbr s v, ¬(G.adj x y ∧ G.adj x z ∧ G.adj y z) →
    ¬G.compl.tri ((G.nbr s v).filter fun i => ¬G.coveredBy x y z i)) ∧
  ∀ z ∈ G.pool (insert v s) x y ∩ (s \ G.nbr s v), ¬G.earlierTest (insert v s)
    (s \ G.nbr s v) x y z

theorem initial_base (a : G.legal (insert x (insert v s)))
    (b : G.legal (insert y (insert v s)))
    (hx : x ∉ insert v s) (hy : y ∉ insert v s) (xy : x ≠ y)
    (e : ¬G.adj x v) (d : ¬G.adj y v) (ad : G.admissible (G.nbr s v))
    (ok : G.pairOK (G.nbr s v) (G.nbr (G.nbr s v) x) (G.nbr (G.nbr s v) y) (G.adj x y)) :
    G.legal (insert x (insert y (insert v (G.nbr s v)))) := by
  have sub := G.nbr_subset s v
  have l : x ∉ G.nbr s v := fun h => hx (mem_insert_of_mem (sub h))
  have r : y ∉ G.nbr s v := fun h => hy (mem_insert_of_mem (sub h))
  have i : x ≠ v := fun h => hx (mem_insert.mpr (.inl h))
  have j : y ≠ v := fun h => hy (mem_insert.mpr (.inl h))
  have q : G.nbr (insert x (insert y (G.nbr s v))) v = G.nbr s v := by
    rw [center_nbr_off G _ (show ¬G.adj v x from fun w => e (G.symm w)),
      center_nbr_off G _ (show ¬G.adj v y from fun w => d (G.symm w))]
    ext w
    simp [nbr]
  have t := (pair_center ad
    (legal_sub (insert_subset_insert x (Subset.trans sub (subset_insert ..))) a)
    (legal_sub (insert_subset_insert y (Subset.trans sub (subset_insert ..))) b)
    l r xy (by simp [i.symm,j.symm,G.nbr_excludes]) q).mpr ok
  rwa [insert_comm v x,insert_comm v y] at t

theorem allowed_iff (a : G.legal (insert x (insert v s)))
    (b : G.legal (insert y (insert v s))) (hv : v ∉ s)
    (hx : x ∉ insert v s) (hy : y ∉ insert v s) (xy : x ≠ y)
    (e : ¬G.adj x v) (d : ¬G.adj y v) (ad : G.admissible (G.nbr s v))
    (ok : G.pairOK (G.nbr s v) (G.nbr (G.nbr s v) x) (G.nbr (G.nbr s v) y) (G.adj x y)) :
    G.legal (insert x (insert y (insert v s))) ↔ G.allowed s v x y := by
  have eq := full_pair_checks a b hv hx hy xy e d
  rw [earliest_or_base (G:=G) (M:=s \ G.nbr s v) hx hy] at eq
  constructor
  · intro h
    obtain ⟨c,i,_,r⟩ := eq.mp h
    refine ⟨c,i,?_,r⟩
    intro z m f
    obtain ⟨j,k⟩ := mem_sdiff.mp m
    have iv : x ≠ v := fun w => hx (mem_insert.mpr (.inl w))
    have jv : y ≠ v := fun w => hy (mem_insert.mpr (.inl w))
    have xv : ¬G.adj v x := fun w => e (G.symm w)
    have yv : ¬G.adj v y := fun w => d (G.symm w)
    have zv : ¬G.adj v z := fun w => k (mem_filter.mpr ⟨j,w⟩)
    have xz : x ≠ z := fun w => hx (mem_insert_of_mem (w.symm ▸ j))
    have yz : y ≠ z := fun w => hy (mem_insert_of_mem (w.symm ▸ j))
    have p := uncovered_exclusion (x:=x) (y:=y) (z:=z) (v:=v) h.2.2
      (by simp) (by simp [miss,iv,xv]) (by simp [miss,jv,yv])
      (mem_filter.mpr ⟨by simp [j],fun w => hv (w ▸ j),zv⟩) xy xz yz f
    rwa [center_nbr_off G _ xv,center_nbr_off G _ yv,center_nbr_off G _ (G.loop v)] at p
  · rintro ⟨c,i,_,r⟩
    refine eq.mpr ⟨c,i,?_,r⟩
    intro w sub n
    have l := initial_base a b hx hy xy e d ad ok
    have u : w ⊆ insert v (G.nbr s v) := by
      intro j m
      obtain ⟨p,q⟩ := mem_sdiff.mp (sub m)
      exact mem_insert.mpr ((mem_insert.mp p).imp_right fun t =>
        Classical.byContradiction fun z => q (mem_sdiff.mpr ⟨t,z⟩))
    have upper := Subset.trans (G.nbr_subset s v) (subset_insert v s)
    have lx := legal_sub (insert_subset_insert x (insert_subset (mem_insert_self ..) upper)) a
    have ly := legal_sub (insert_subset_insert y (insert_subset (mem_insert_self ..) upper)) b
    have off := insert_subset (mem_insert_self v s) upper
    exact (pair_hits lx.2.2 ly.2.2 (fun w => hx (off w)) (fun w => hy (off w)) xy).mp l.2.2 w u n

end A404254Lean.Graph
