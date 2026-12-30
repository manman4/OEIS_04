import A404254Lean.PathFrame

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem maxColorOff (m : i ∈ I) {U : Vertices} (sz : U.card = 4)
    (sub : U ⊆ G.nbr O i) (ds : Disjoint U (G.nbr O b))
    {w : ℕ} (wb : w ∈ G.nbr O b) : ¬G.adj i w := by
  have eq := eq_of_subset_of_card_le sub ((p.colorLimit m).trans sz.ge)
  exact fun e => disjoint_right.mp ds wb
    (eq.symm ▸ (show w ∈ G.nbr O i from mem_filter.mpr ⟨(mem_filter.mp wb).1,e⟩))

theorem colorUsed (m : i ∈ I) (ua : u ∈ G.nbr O a)
    (mx : x ∈ G.rest O a b) (my : y ∈ G.rest O a b) (mz : z ∈ G.rest O a b)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (iu : G.adj i u) (ix : G.adj i x) (iy : G.adj i y) (iz : G.adj i z)
    {w : ℕ} (wb : w ∈ G.nbr O b) : ¬G.adj i w := by
  have q : ∀ t ∈ G.rest O a b, t ≠ u :=
    fun t l e => (mem_sdiff.mp l).2 (mem_union_left _ (e.symm ▸ ua))
  have d : u ∉ ({x,y,z} : Vertices) := by simp [(q _ mx).symm,(q _ my).symm,(q _ mz).symm]
  apply p.maxColorOff m (U:={u,x,y,z}) _ _ _ wb
  · rw [card_insert_of_notMem d,triple_card xy xz yz]
  · simp [nbr,insert_subset_iff,(mem_filter.mp ua).1,(mem_sdiff.mp mx).1,
      (mem_sdiff.mp my).1,(mem_sdiff.mp mz).1,iu,ix,iy,iz]
  · refine disjoint_left.mpr ?_
    intro t h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact disjoint_left.mp p.sidesApart ua e
    · exact (mem_sdiff.mp mx).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp my).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp mz).2 (mem_union_right _ e)

theorem acrossLimit (mx : x ∈ G.rest O a b)
    {U : Vertices} (sz : U.card = 3) (sub : U ⊆ G.nbr O x)
    (ds : Disjoint U (G.nbr O b))
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (ix : G.adj i x) (jx : G.adj j x) :
    ∃ w ∈ G.nbr O b, G.paint I x w ∧ ∀ r ∈ G.nbr O b, G.adj x r → r = w := by
  have xo := (mem_sdiff.mp mx).1
  have h := (nbr_small (p.offGraph xo) p.g.free p.g.hit).2
  have part := deg_split p.offGraph G x
  have s2 : ({i,j} : Vertices) ⊆ G.nbr (s \ O) x := by
    have out : ∀ t ∈ I, t ∉ O := fun t e r => disjoint_left.mp p.separate r e
    simp [insert_subset_iff,nbr,p.inGraph hi,p.inGraph hj,out i hi,out j hj,G.symm ix,G.symm jx]
  have bound := card_le_card s2
  simp only [card_insert_of_notMem (show i ∉ ({j} : Vertices) by simp [ij]),card_singleton] at bound
  have m : x ∈ G.rest O b a := by rwa [rest,union_comm]
  obtain ⟨w,wb,xw⟩ := p.swapEnds.touchesSide m
  have only : ∀ r ∈ G.nbr O b, G.adj x r → r = w := by
    intro r rb xr
    by_contra e
    have su : U ∪ {r,w} ⊆ G.nbr O x := union_subset sub
      (insert_subset (mem_filter.mpr ⟨(mem_filter.mp rb).1,xr⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp wb).1,xw⟩)))
    have c := card_le_card su
    rw [card_union_of_disjoint (ds.mono_right
      (insert_subset rb (singleton_subset_iff.mpr wb))),sz] at c
    simp [e] at c
    omega
  exact ⟨w,wb,p.uniqueAcross mx (fun _ m' => mem_singleton.mpr
    (only _ (mem_filter.mp m').1 (mem_filter.mp m').2)),only⟩

theorem pathAcross (f : G.PathFrame I O a b x u v y z)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (ix : G.adj i x) (jx : G.adj j x) :
    ∃ w ∈ G.nbr O b, G.paint I x w ∧ ∀ r ∈ G.nbr O b, G.adj x r → r = w := by
  have ua : u ∈ G.nbr O a := by simp [f.left]
  have uy : u ≠ y := fun t => (mem_sdiff.mp f.my).2 (mem_union_left _ (t ▸ ua))
  have uz : u ≠ z := fun t => (mem_sdiff.mp f.mz).2 (mem_union_left _ (t ▸ ua))
  apply p.acrossLimit f.mx (triple_card uy uz f.diff) _ _ hi hj ij ix jx
  · simp [insert_subset_iff,nbr,(mem_filter.mp ua).1,(mem_sdiff.mp f.my).1,
      (mem_sdiff.mp f.mz).1,G.symm f.ux.1,f.xy,f.xz]
  · refine disjoint_left.mpr ?_
    intro t h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact disjoint_left.mp p.sidesApart ua e
    · exact (mem_sdiff.mp f.my).2 (mem_union_right _ e)
    · exact (mem_sdiff.mp f.mz).2 (mem_union_right _ e)

end Pages
end A404254Lean.Graph
