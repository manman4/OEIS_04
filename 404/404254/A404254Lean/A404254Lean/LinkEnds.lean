import A404254Lean.DutyCount

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

structure Leaves (G : Graph) (L : Vertices) (i j : ℕ) : Prop where
  six : L.card = 6
  nt : ¬G.tri L
  diff : i ≠ j
  a : i ∈ L
  b : j ∈ L
  da : (G.nbr L i).card = 1
  db : (G.nbr L j).card = 1
  reg : ∀ t ∈ L, t ≠ i → t ≠ j → (G.nbr L t).card = 2

theorem SixLink.leaf_cases (g : G.SixLink s x L D) :
    G.SmallRegular L ∨ ∃ i j, G.Leaves L i j := by
  obtain ⟨e,q,_,c⟩ := g.linkEdges
  let A := L.filter fun i => (G.nbr L i).card = 1
  have r (t) (m : t ∈ L) (n : t ∉ A) : (G.nbr L t).card = 2 := by
    have u : (G.nbr L t).card ≠ 1 := fun h => n (mem_filter.mpr ⟨m,h⟩)
    obtain ⟨l,h⟩ := g.linkDegree m
    omega
  change A.card + _ = 12 at c
  rcases q with rfl|rfl
  · obtain ⟨i,j,d,h⟩ := card_eq_two.mp (show A.card = 2 by omega)
    have m : i ∈ A := by simp [h]
    have n : j ∈ A := by simp [h]
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨w,t⟩ := mem_filter.mp n
    exact .inr ⟨i,j,g.six,g.linkThin,d,u,w,v,t,fun k l a b => r k l (by simp [h,a,b])⟩
  have b := card_eq_zero.mp (show A.card = 0 by omega)
  exact .inl ⟨by rw [g.six]; decide,fun t m => r t m (by simp [b]),g.linkThin⟩

namespace Leaves
variable (p : G.Leaves L i j)
include p

theorem regularRest {U : Vertices} (m : i ∈ U) (n : j ∈ U)
    (size : (L \ U).card ≤ 7) (closed : ∀ t ∈ U, G.nbr L t ⊆ U) :
    G.SmallRegular (L \ U) := by
  refine ⟨size,?_,fun a => p.nt (tri_mono sdiff_subset a)⟩
  intro t q
  obtain ⟨tl,tu⟩ := mem_sdiff.mp q
  have h : G.nbr (L \ U) t = G.nbr L t := by
    apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
    intro z r
    obtain ⟨zl,tz⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zl,fun o =>
      tu (closed z o (mem_filter.mpr ⟨tl,G.symm tz⟩))⟩,tz⟩
  rw [h]
  exact p.reg t tl (fun e => tu (e.symm ▸ m)) (fun e => tu (e.symm ▸ n))

theorem splitEdge (e : G.adj i j) :
    G.nbr L i = {j} ∧ G.nbr L j = {i} ∧ ∃ f, G.CycleOrder (L \ {i,j}) 3 f := by
  have a := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (show j ∈ G.nbr L i from mem_filter.mpr ⟨p.b,e⟩)) (by simp [p.da])).symm
  have b := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (show i ∈ G.nbr L j from mem_filter.mpr ⟨p.a,G.symm e⟩)) (by simp [p.db])).symm
  have h := card_sdiff_of_subset (insert_subset p.a (singleton_subset_iff.mpr p.b))
  simp [p.diff,p.six] at h
  refine ⟨a,b,?_⟩
  have q := p.regularRest (U := {i,j}) (by simp) (by simp) (by omega) (by
    intro t m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> simp [a,b])
  exact q.cycle_order (by decide : 1 ≤ 3) h

end Leaves
end A404254Lean.Graph
