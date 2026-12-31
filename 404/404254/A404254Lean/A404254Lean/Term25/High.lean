import A404254Lean.Term25.Gaps
import A404254Lean.Term25.Fourteen

/-! At degree fourteen: consequences before and after excluding a center in a four. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s A B J : Vertices} {x y z v : ℕ}

theorem center_four (m : v ∈ s) :
    (∃ I, Four G s I ∧ v ∈ I) ↔ ¬G.alphaLE (G.miss s v) 2 := by
  constructor
  · rintro ⟨I,⟨u,c,i⟩,p⟩ a
    have t : I.erase v ⊆ G.miss s v := by
      intro j mj
      obtain ⟨l,k⟩ := mem_erase.mp mj
      exact mem_filter.mpr ⟨u k,l,i p k⟩
    have := a _ t (indep_sub (erase_subset ..) i)
    rw [card_erase_of_mem p,c] at this
    omega
  intro a
  obtain ⟨I,t,c,i⟩ := not_not.mp (mt alpha_iff.mpr a)
  exact ⟨insert v I,⟨insert_subset m (Subset.trans t (G.miss_subset ..)),
    by rw [card_insert_of_notMem (miss_excludes t),c],miss_indep_extend t i⟩,mem_insert_self ..⟩

theorem high_size (m : v ∈ s) (n : s.card = 25) (d : (G.nbr s v).card = 14) :
    (G.miss s v).card = 10 := by have := G.card_nbr_add_miss m; omega

theorem sees_triple (a : SeesTwo G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (p : x ∈ G.miss s v) (o : x ∉ J) :
    2 ≤ (G.nbr J x).card := by
  obtain ⟨u,d,e⟩ := mem_filter.mp p
  have l := a (insert v J) (insert_subset m (Subset.trans j (G.miss_subset ..)))
    (by rw [card_insert_of_notMem (miss_excludes j),n]) (miss_indep_extend j i)
    x u (by simp [d,o])
  have k : ¬G.adj x v := fun t => e (G.symm t)
  simpa [nbr,filter_insert,k] using l

theorem two_edges (a : SeesTwo G s) (m : v ∈ s) (u : A ⊆ G.miss s v)
    (c : A.card = 4) : ¬G.indep A ∧ ∀ x y, ¬Lone G A x y := by
  have h (x) (p : x ∈ A) (i : G.indep (A.erase x)) : 2 ≤ (G.nbr (A.erase x) x).card :=
    sees_triple a m (Subset.trans (erase_subset ..) u) (by rw [card_erase_of_mem p,c])
      i (u p) (notMem_erase x A)
  constructor
  · intro i
    obtain ⟨x,p⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y,q⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (h x p (indep_sub (erase_subset ..) i)))
    exact i p (mem_erase.mp (mem_filter.mp q).1).2 (mem_filter.mp q).2
  intro x y r
  have f : G.indep (A.erase x) := by
    intro j p k q e
    obtain ⟨b,w⟩ := mem_erase.mp p
    obtain ⟨l,z⟩ := mem_erase.mp q
    exact (r.only j w k z e).elim (fun g => b g.1) (fun g => l g.2)
  have t : G.nbr (A.erase x) x ⊆ {y} := by
    intro j p
    obtain ⟨l,e⟩ := mem_filter.mp p
    exact mem_singleton.mpr ((r.only _ r.left _ (mem_erase.mp l).2 e).resolve_right
      (fun g => (mem_erase.mp l).1 g.2)).2
  have := (h _ r.left f).trans (card_le_card t)
  simp at this

theorem Bad.high_row (b : Bad G s) (p : x ∈ G.miss s v)
    (u : A ⊆ G.nbr s v) (c : A.card = 7) (t : ¬G.tri A) : G.hasEdge (G.nbr A x) :=
  b.row7 (mem_filter.mp p).1 (Subset.trans u (G.nbr_subset ..))
    (fun h => (mem_filter.mp p).2.2 (mem_filter.mp (u h)).2) c t

theorem Bad.triangle_common (b : Bad G s) (t : A ⊆ s) (i : x ∈ s) (j : y ∈ s)
    (k : z ∈ s) (e : G.adj x y) (f : G.adj x z) (g : G.adj y z) :
    G.indep (G.nbr A x ∩ G.nbr A y ∩ G.nbr A z) := by
  have u := b.pair_free i j (Subset.refl _) e
  have n := indep_nbr u (show z ∈ G.nbr s x ∩ G.nbr s y from
    mem_inter.mpr ⟨mem_filter.mpr ⟨k,f⟩,mem_filter.mpr ⟨k,g⟩⟩)
  have eq : G.nbr (G.nbr s x ∩ G.nbr s y) z = (G.nbr s x ∩ G.nbr s y) ∩ G.nbr s z :=
    G.nbr_inter (Subset.trans inter_subset_left (G.nbr_subset s x)) z
  rw [eq] at n
  exact indep_sub (inter_subset_inter (inter_subset_inter
    (filter_subset_filter _ t) (filter_subset_filter _ t)) (filter_subset_filter _ t)) n

theorem Bad.clique_common (b : Bad G s) (u : A ⊆ s) (c : A.card = 4) (i : G.clique A)
    (p : x ∈ s) : ¬(∀ y ∈ A, G.adj y x) := by
  intro h
  have j : A ⊆ G.nbr s x := fun y k => mem_filter.mpr ⟨u k,G.symm (h y k)⟩
  exact (Nat.lt_irrefl 4) (c ▸ nbr_free p b.free A j i)

theorem Bad.distinct (b : Bad G s) (u : A ⊆ s) (i : x ∈ s) (j : y ∈ s)
    (e : G.adj x y) (t : G.tri (G.nbr A x)) : G.nbr A x ≠ G.nbr A y := by
  intro q
  have l := b.pair_free i j u e
  rw [← q,inter_self] at l
  exact l t

theorem Bad.outside_mask (b : Bad G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (p : x ∈ G.miss s v) (o : x ∉ J) :
    G.alphaLE (G.nbr s v \ G.nbr (G.nbr s v) x) 2 := by
  apply alpha_iff.mpr
  rintro ⟨I,l,k,w⟩
  have h : I ⊆ G.nbr s v := Subset.trans l sdiff_subset
  have e : x ∉ I := fun r => (mem_filter.mp p).2.2 (mem_filter.mp (h r)).2
  have r : x ∈ gaps G I (G.miss s v) := mem_filter.mpr ⟨p,fun z t g =>
    (mem_sdiff.mp (l t)).2 (mem_filter.mpr ⟨h t,G.symm g⟩)⟩
  exact o (gap_three b m h w k r j n i)

/-- The inherited bound on the non-neighbours already forces a triangle.
No use of the extra exclusion of a four-clique on this branch is necessary. -/
theorem Bad.remaining_triangle (b : Bad G s) (m : v ∈ s) (n : s.card = 25)
    (d : (G.nbr s v).card = 14) (j : J ⊆ G.miss s v) (k : J.card = 3) :
    G.tri (G.miss s v \ J) :=
  b.outside m _ sdiff_subset (by rw [card_sdiff_of_subset j,high_size m n d,k])

theorem high_cross (b : Bad G s) (m : v ∈ s) (u : A ⊆ G.miss s v)
    (t : B ⊆ G.nbr s v) (c : A.card + B.card = 8) (f : ¬G.tri A) (g : ¬G.tri B) :
    (strikes G A B ∨ strikes G B A) ∧ (G.indep A → strikes G A B) := by
  have j := b.cross (Subset.trans u (G.miss_subset ..)) (Subset.trans t (G.nbr_subset ..))
    ((partition G m).2.1.symm.mono u t) c f g
  exact ⟨j,fun i => j.resolve_right (no_strike i)⟩

end A404254Lean.Term25
