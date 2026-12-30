import A404254Lean.BookParts

namespace A404254Lean.Graph
open Finset
open scoped Classical
noncomputable section
variable {G : Graph} {s I O U J : Vertices} {a b : ℕ}

/-- Add a collection of independent colors, none of which covers an edge. -/
theorem add_unused (ind : G.indep J) (f : ¬G.tri U)
    (h : ∀ i ∈ J, G.indep (G.nbr U i)) : ¬G.tri (U ∪ J) := by
  induction J using Finset.induction_on with
  | empty => simpa using f
  | @insert i J _ ih =>
    have e : G.nbr (U ∪ J) i = G.nbr U i := by
      ext x
      simp only [nbr,mem_filter,mem_union]
      exact ⟨fun ⟨u,t⟩ => ⟨u.resolve_right (fun m => ind (mem_insert_self ..)
        (mem_insert_of_mem m) t),t⟩,fun ⟨m,t⟩ => ⟨.inl m,t⟩⟩
    rw [union_insert,tri_insert_iff,e,not_or]
    exact ⟨ih (indep_sub (subset_insert ..) ind) (fun j m => h j (mem_insert_of_mem m)),
      indep_no_edge.mp (h _ (mem_insert_self ..))⟩

def colors (G : Graph) (I U : Vertices) : Vertices :=
  I.filter (fun i => G.hasEdge (G.nbr U i))

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem colorEstimate (sub : U ⊆ O) (f : ¬G.tri U) :
    let J := I \ G.colors I U
    ¬G.tri (U ∪ J) ∧ (U ∪ J).card = U.card + (3 - (G.colors I U).card) ∧
      U ∪ J ⊆ s := by
  intro J
  have q : J ⊆ I := sdiff_subset
  refine ⟨add_unused (indep_sub q p.pageInd) f ?_,?_,
    union_subset (Subset.trans sub p.offGraph) (Subset.trans q p.inGraph)⟩
  · intro i m
    exact indep_no_edge.mpr fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨q m,h⟩)
  · rw [card_union_of_disjoint (p.separate.mono sub q)]
    unfold J
    rw [card_sdiff_of_subset (show G.colors I U ⊆ I from filter_subset ..),p.count]

/-- U lies off the b-side, i.e. in A union R. Switching endpoints gives
the same bound on B union R. -/
theorem colorsBound (sub : U ⊆ O) (off : Disjoint U (G.nbr O b)) (f : ¬G.tri U) :
    U.card ≤ (G.colors I U).card + 2 := by
  let J := I \ G.colors I U
  obtain ⟨thin,c,t⟩ := p.colorEstimate sub f
  have nb : b ∉ U ∪ J := by
    intro e
    exact (mem_union.mp e).elim (fun m => p.swapEnds.offOuter (sub m))
      (fun m => p.swapEnds.offPage (mem_sdiff.mp m).1)
  have r : G.nbr (U ∪ J) b ⊆ I := by
    intro x hx
    obtain ⟨y,z⟩ := mem_filter.mp hx
    exact (mem_union.mp y).elim
      (fun m => False.elim (disjoint_left.mp off m (mem_filter.mpr ⟨sub m,z⟩)))
      (fun m => (mem_sdiff.mp m).1)
  have h := covered p.hb p.g.hit t nb (indep_sub r p.pageInd)
  have l := (card_le_b (Subset.refl _) thin).trans_lt (hits_iff.mp h)
  omega

theorem threeFour (sub : U ⊆ O) (off : Disjoint U (G.nbr O b)) (f : ¬G.tri U) :
    (U.card = 3 → 1 ≤ (G.colors I U).card) ∧
    (U.card = 4 → 2 ≤ (G.colors I U).card) := by
  have := p.colorsBound sub off f
  omega

theorem outerFive (sub : U ⊆ O) (c : U.card = 5)
    (u : G.indep (G.nbr U a)) (v : G.indep (G.nbr U b)) : G.tri U := by
  have ha : a ∉ U := fun e => p.offOuter (sub e)
  have hb : b ∉ U := fun e => p.swapEnds.offOuter (sub e)
  have w := p.g.hit _ (insert_subset p.ha (insert_subset p.hb (Subset.trans sub p.offGraph)))
    (by simp [ne p.ab,ha,hb,c])
  rw [pair_triangle] at w
  rcases w with r|r|r|⟨_,x,h⟩
  · exact r
  · exact absurd r (indep_no_edge.mp u)
  · exact absurd r (indep_no_edge.mp v)
  · obtain ⟨e,d⟩ := mem_inter.mp h
    exact False.elim (disjoint_left.mp p.sidesApart (filter_subset_filter _ sub e)
      (filter_subset_filter _ sub d))

end Pages
end
end A404254Lean.Graph
