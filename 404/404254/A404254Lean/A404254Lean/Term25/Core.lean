import A404254Lean.Cover

/-! Local consequences of a counterexample at order 25. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s t u : Vertices} {v : ℕ}

/-- The two hereditary restrictions. The order is supplied separately. -/
structure Bad (G : Graph) (s : Vertices) : Prop where
  free : G.free s 5
  hits : G.hits s 8

theorem lower_iff : 8 ≤ F 25 ↔ ∀ (G : Graph) (s : Vertices), s.card = 25 → ¬Bad G s := by
  rw [F_lower_iff]
  exact ⟨fun h g S n b => h g S n b.free b.hits,fun h g S n f a => h g S n ⟨f,a⟩⟩

theorem Bad.sub (b : Bad G s) (h : t ⊆ s) : Bad G t :=
  ⟨free_sub h b.free, hits_sub h b.hits⟩

theorem Bad.small (b : Bad G s) (h : t ⊆ s) (f : ¬G.tri t) : t.card ≤ 7 :=
  Nat.le_of_lt_succ ((card_le_b h f).trans_lt (hits_iff.mp b.hits))

theorem six (h : ¬G.tri s) (n : 6 ≤ s.card) :
    ∃ t ⊆ s, t.card = 3 ∧ G.indep t := by
  by_contra hn
  have := tri_free_bound_two h (alpha_iff.mpr hn)
  omega

theorem nine_bounds (f : G.free s 4) (a : G.alphaLE s 2) (h : v ∈ s) :
    (G.nbr s v).card ≤ 5 ∧ (G.miss s v).card ≤ 3 := by
  refine ⟨tri_free_bound_two (free_three_iff.mp (nbr_free h f))
    (alpha_sub (G.nbr_subset s v) a), ?_⟩
  have c : G.clique (G.miss s v) := by
    intro x hx y hy ne'
    by_contra e
    have z := miss_alpha (k:=1) a h _ (insert_subset hx (singleton_subset_iff.mpr hy))
      (indep_pair e)
    simp [ne'] at z
  exact Nat.le_of_lt_succ (f _ (G.miss_subset s v) c)

theorem Bad.alpha (b : Bad G s) (n : s.card = 25) : G.alphaLE s 4 := by
  apply alpha_iff.mpr
  rintro ⟨t,ht,ct,it⟩
  obtain ⟨u,hu,cu,iu⟩ := ramsey_fourteen (free_sub (sdiff_subset (s:=s) (t:=t)) b.free)
    (by rw [card_sdiff_of_subset ht]; omega)
  have l := union_bound (Subset.trans hu sdiff_subset) ht
    (disjoint_of_subset_left hu sdiff_disjoint) iu it
  have := hits_iff.mp b.hits
  omega

theorem Bad.meet (b : Bad G s) (ht : t ⊆ s) (hu : u ⊆ s)
    (it : G.indep t) (iu : G.indep u) (ct : t.card = 4) (cu : u.card = 4) :
    ¬Disjoint t u := by
  intro e
  have := union_bound ht hu e it iu
  have := hits_iff.mp b.hits
  omega

theorem Bad.inside (b : Bad G s) (h : v ∈ s) (sub : t ⊆ G.nbr s v) :
    G.free t 4 ∧ ∀ x ∈ t, ¬G.tri (G.nbr t x) ∧ (G.nbr t x).card < 8 := by
  have f := free_sub sub (nbr_free h b.free)
  exact ⟨f, fun _ hx => nbr_small hx f (hits_sub (Subset.trans sub (G.nbr_subset s v)) b.hits)⟩

theorem Bad.outside (b : Bad G s) (h : v ∈ s) : G.hits (G.miss s v) 7 := by
  refine covered h b.hits (G.miss_subset s v) (miss_excludes (Subset.refl _)) ?_
  intro i hi
  exact absurd (mem_filter.mp hi).2 (mem_filter.mp (mem_filter.mp hi).1).2.2

theorem member_three (f : G.free s 4) (h : G.hits s 8) (n : s.card = 12) (i : v ∈ s) :
    ∃ t ⊆ s, t.card = 3 ∧ G.indep t ∧ v ∈ t := by
  have d := (nbr_small i f h).2
  have := G.card_nbr_add_miss i
  obtain ⟨x,hx,y,hy,xy,m⟩ := exists_nonedge (free_sub (G.miss_subset s v) f) (by omega)
  have p := insert_subset hx (singleton_subset_iff.mpr hy)
  exact ⟨_,insert_subset i (Subset.trans p (G.miss_subset s v)),
    triple_card (mem_filter.mp hx).2.1.symm (mem_filter.mp hy).2.1.symm xy,
    miss_indep_extend p (indep_pair m),mem_insert_self ..⟩

theorem second_three (f : G.free s 4) (n : s.card = 12) (ht : t ⊆ s) (ct : t.card = 3) :
    ∃ u ⊆ s, u.card = 3 ∧ G.indep u ∧ Disjoint u t := by
  obtain ⟨u,h,c,i⟩ := ramsey_nine (free_sub (sdiff_subset (s:=s) (t:=t)) f)
    (by rw [card_sdiff_of_subset ht]; omega)
  exact ⟨u,Subset.trans h sdiff_subset,c,i,disjoint_of_subset_left h sdiff_disjoint⟩

end A404254Lean.Term25
