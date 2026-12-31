import A404254Lean.Term25.Views

/-! The same small clique filters apply to cliques, to fifth vertices,
and to the triangle plus an independent matching of missed edges. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s C D : Vertices} {v x : ℕ}

theorem strict_masks (b : Bad G s) (p : C ⊆ s) (i : G.clique C) (u : D ⊆ s)
    (t : ∀ y ∈ C, G.tri (G.nbr D y))
    (key : ℕ → ℕ) (faithful : ∀ y ∈ C, ∀ z ∈ C, key y = key z → G.nbr D y = G.nbr D z) :
    ∃ xs : List ℕ, xs.toFinset = C ∧ xs.length = C.card ∧
      xs.Pairwise (fun y z => key y < key z) := by
  obtain ⟨xs,nd,e,k,o,_⟩ := permute_rows C key
  refine ⟨xs,e,k,?_⟩
  apply List.pairwise_iff_get.mpr
  intro a c h
  have sub (j : Fin xs.length) : xs.get j ∈ C := by
    rw [← e, List.mem_toFinset]
    exact List.get_mem ..
  have le := List.pairwise_iff_get.mp o a c h
  have ne' : xs.get a ≠ xs.get c := List.pairwise_iff_get.mp nd a c h
  exact lt_of_le_of_ne le (fun eq => b.distinct u (p (sub a)) (p (sub c))
    (i (sub a) (sub c) ne') (t _ (sub a)) (faithful _ (sub a) _ (sub c) eq))

structure LocalRows (G : Graph) (H D : Vertices) : Prop where
  pairs : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
    (G.adj i j → MayJoin G H i j) ∧ (¬G.adj i j → MayMiss G H i j)
  triangles : ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, G.adj i j → G.adj i k → G.adj j k →
    G.indep (G.nbr H i ∩ G.nbr H j ∩ G.nbr H k)
  fours : ∀ A ⊆ D, A.card = 4 → G.clique A → ∀ z ∈ H, ¬(∀ y ∈ A, G.adj y z)
  tf : ∀ A ⊆ D, A.card = 3 → ¬G.tri A → ∀ Q ⊆ H, Q.card = 5 → ¬G.tri Q →
    strikes G A Q ∨ strikes G Q A

theorem local_rows (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s) (p : D ⊆ G.miss s v) :
    LocalRows G (G.nbr s v) D := by
  have sub := Subset.trans p (G.miss_subset ..)
  exact ⟨fun _ h _ l => high_flags b a m (p h) (p l),
    fun _ h _ l _ j => b.triangle_common (G.nbr_subset ..) (sub h) (sub l) (sub j),
    fun _ u k i _ t => b.clique_common (Subset.trans u sub) k i (mem_filter.mp t).1,
    fun _ u k i _ t q g => (high_cross b m (Subset.trans u p) t (by omega) i g).1⟩

theorem clique_suffix (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : C ⊆ G.miss s v) (i : G.clique C) (k : C.card = 4) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.length = 4 ∧
      Walk key (fun R j => LocalRows G (G.nbr s v) (insert j (C \ R)) ∧
        ∀ y ∈ C \ R, MayJoin G (G.nbr s v) j y) 0 C xs := by
  have keep : ∀ R ⊆ C, ∀ j ∈ R, (∀ y ∈ R, key j ≤ key y) →
      LocalRows G (G.nbr s v) (insert j (C \ R)) ∧
        ∀ y ∈ C \ R, MayJoin G (G.nbr s v) j y := by
    intro R u j h _
    refine ⟨local_rows b a m (Subset.trans (insert_subset (u h) sdiff_subset) p),?_⟩
    intro y l
    obtain ⟨r,t⟩ := mem_sdiff.mp l
    have d : j ≠ y := fun g => t (g ▸ h)
    exact (high_flags b a m (p (u h)) (p r) d).1 (i (u h) r d)
  obtain ⟨xs,w⟩ := sorted_walk (k:=0) keep (Subset.refl _) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,w.order.2.2.1.trans k,w⟩

theorem extra_rows (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : C ⊆ G.miss s v) (h : x ∈ G.miss s v \ C) :
    LocalRows G (G.nbr s v) (insert x C) ∧
    ∀ y ∈ C, (y ∈ G.nbr C x → MayJoin G (G.nbr s v) x y) ∧
      (y ∉ G.nbr C x → MayMiss G (G.nbr s v) x y) := by
  obtain ⟨w,o⟩ := mem_sdiff.mp h
  refine ⟨local_rows b a m (insert_subset w p),?_⟩
  intro y l
  obtain ⟨pos,neg⟩ := high_flags b a m w (p l) (fun e => o (e ▸ l))
  exact ⟨fun j => pos (mem_filter.mp j).2,fun j => neg (fun e => j (mem_filter.mpr ⟨l,e⟩))⟩

end A404254Lean.Term25
