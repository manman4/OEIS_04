import A404254Lean.Term25.HighCases
import A404254Lean.Term25.Projection

/-! A view contains only a clique and at most one additional outside vertex.
The fifth vertex can change independently for each recorded pattern. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M D C : Vertices} {v x y : ℕ}

structure View (G : Graph) (H D : Vertices) : Prop where
  dis : Disjoint H D
  free : G.free (H ∪ D) 5
  hit : G.hits (H ∪ D) 8
  see : SeesTwo G (H ∪ D)
  size : ∀ z ∈ D, (G.nbr H z).card ≤ 9 ∧
    (¬G.alphaLE (H \ G.nbr H z) 2 → (G.nbr H z).card ≤ 8)

theorem view_of_high (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25) (cap : Cap G s 14)
    (seven : NoHighSeven) (six : NoHighSix) (m : v ∈ s) (c : (G.nbr s v).card = 14)
    (na : G.alphaLE (G.miss s v) 2) (u : D ⊆ G.miss s v) :
    View G (G.nbr s v) D := by
  have p := union_subset (G.nbr_subset s v) (Subset.trans u (G.miss_subset ..))
  exact ⟨(partition G m).2.1.mono_right u,free_sub p b.free,hits_sub p b.hits,a.sub p,
    fun _ l => high_sizes b m n c na (u l) cap (high_in_four b a n cap seven six (p
      (mem_union_right _ l)))⟩

def MayJoin (G : Graph) (H : Vertices) (x y : ℕ) :=
  ¬G.tri (G.nbr H x ∩ G.nbr H y) ∧ ∀ Q ⊆ H, Q.card = 6 → ¬G.tri Q →
    strikes G {x,y} Q ∨ ∃ z ∈ Q, G.adj x z ∧ G.adj y z

def MayMiss (G : Graph) (H : Vertices) (x y : ℕ) :=
  Thin G (gaps G {x,y} H) ∧
    (∀ P ⊆ gaps G {x,y} H, P.card = 2 → G.indep P →
      ∀ J ⊆ H, J.card = 4 → G.indep J → ¬Disjoint P J) ∧
    ∀ Q ⊆ H, Q.card = 6 → ¬G.tri Q → strikes G {x,y} Q

theorem high_flags (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (l : x ∈ G.miss s v) (r : y ∈ G.miss s v) (d : x ≠ y) :
    (G.adj x y → MayJoin G (G.nbr s v) x y) ∧
    (¬G.adj x y → MayMiss G (G.nbr s v) x y) := by
  have p : ({x,y} : Vertices) ⊆ G.miss s v := by simp [insert_subset_iff,l,r]
  have tf : ¬G.tri {x,y} := free_three_iff.mp (fun _ u _ =>
    lt_of_le_of_lt (card_le_card u) (by simp [d]))
  constructor
  · intro e
    refine ⟨b.pair_free (mem_filter.mp l).1 (mem_filter.mp r).1 (G.nbr_subset ..) e,?_⟩
    intro Q u k t
    rcases (high_cross b m p u (by simp [d,k]) tf t).1 with j|⟨z,j,w,h,q,g,f⟩
    · exact .inl j
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨g₁,g₂⟩ := mem_filter.mp g
    have ne' := ne f
    right
    refine ⟨z,j,?_⟩
    simp only [mem_insert,mem_singleton] at h₁ g₁
    rcases h₁ with rfl|rfl <;> rcases g₁ with rfl|rfl <;>
      first | exact ⟨G.symm h₂,G.symm g₂⟩ | exact ⟨G.symm g₂,G.symm h₂⟩ | exact (ne' rfl).elim
  intro e
  obtain ⟨h,j⟩ := high_gaps b a m l r d e
  exact ⟨h,j,fun _ u k t => (high_cross b m p u (by simp [d,k]) tf t).2 (indep_pair e)⟩

theorem links_between (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (l : x ∈ G.miss s v \ C) (p : C ⊆ G.miss s v) (k : C.card = 4) (i : G.clique C) :
    (C.filter fun y => ¬MayMiss G (G.nbr s v) x y) ⊆ G.nbr C x ∧
    G.nbr C x ⊆ (C.filter fun y => MayJoin G (G.nbr s v) x y) ∧ G.nbr C x ≠ C := by
  obtain ⟨h,o⟩ := mem_sdiff.mp l
  have f (y) (j : y ∈ C) := high_flags b a m h (p j) (fun g => o (g ▸ j))
  refine ⟨?_,?_,?_⟩
  · intro y j
    obtain ⟨t,r⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨t,(forces (f y t).1 (f y t).2).1 r⟩
  · intro y j
    obtain ⟨t,r⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨t,(f y t).1 r⟩
  intro eq
  exact b.clique_common (Subset.trans p (G.miss_subset ..)) k i (mem_filter.mp h).1
    (fun y j => G.symm (mem_filter.mp (show y ∈ G.nbr C x by rwa [eq])).2)

end A404254Lean.Term25
