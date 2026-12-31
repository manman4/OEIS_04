import A404254Lean.Term25.Family
import A404254Lean.Term25.Parity

/-! A common omission of two or three rows, and the tests it forces. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I J P M A : Vertices} {v x y : ℕ}

noncomputable def gaps (G : Graph) (I M : Vertices) :=
  M.filter fun z => ∀ i ∈ I, ¬G.adj i z

theorem gap_four (b : Bad G s) (m : v ∈ s) (u : I ⊆ G.nbr s v)
    (i : G.indep I) (p : P ⊆ gaps G I (G.miss s v)) (k : G.indep P)
    (c : I.card + P.card = 4) (t : J ⊆ G.miss s v) (d : J.card = 3) (j : G.indep J) :
    ¬Disjoint P J := by
  have q : P ⊆ G.miss s v := Subset.trans p (filter_subset ..)
  have dis := (partition G m).2.1
  have h : G.indep (I ∪ P) := by
    intro x hx y hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with f|f
    · exact i a f
    · exact (mem_filter.mp (p f)).2 _ a
    · exact fun e => (mem_filter.mp (p a)).2 _ f (G.symm e)
    exact k a f
  have sub := union_subset (Subset.trans u (G.nbr_subset s v)) (Subset.trans q (G.miss_subset s v))
  have o : v ∉ I ∪ P := fun z => (partition G m).2.2.1 (union_subset_union u q z)
  have l := b.touch m t d j sub ((card_union_of_disjoint (dis.mono u q)).trans c) h o
  intro bad
  apply l
  apply disjoint_left.mpr
  intro z w r
  obtain ⟨a,f⟩ := mem_inter.mp w
  exact disjoint_left.mp bad ((mem_union.mp a).resolve_left
    (fun g => disjoint_left.mp dis (u g) f)) r

theorem gap_pair (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s) (l : x ∈ G.nbr s v)
    (r : y ∈ G.nbr s v) (d : x ≠ y) (e : ¬G.adj x y) :
    let D := gaps G {x,y} (G.miss s v)
    Thin G D ∧ ∀ P ⊆ D, P.card = 2 → G.indep P →
      ∀ J ⊆ G.miss s v, J.card = 3 → G.indep J → ¬Disjoint P J := by
  have mx := (mem_filter.mp l).1
  have my := (mem_filter.mp r).1
  let D := gaps G {x,y} (G.miss s v)
  have sub : D ⊆ G.miss s x ∩ G.miss s y := by
    intro z h
    obtain ⟨u,k⟩ := mem_filter.mp h
    have t := (mem_filter.mp u).1
    have dj := (partition G m).2.1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨t,fun f => disjoint_left.mp dj l (f ▸ u),
      k x (by simp)⟩,mem_filter.mpr ⟨t,fun f => disjoint_left.mp dj r (f ▸ u),k y (by simp)⟩⟩
  constructor
  · intro z h
    exact (card_le_card (filter_subset_filter _ sub)).trans (a.matching mx my d e (sub h))
  intro P p c i J t n j
  exact gap_four b m (insert_subset l (singleton_subset_iff.mpr r)) (indep_pair e) p i
    (by simp [d,c]) t n j

theorem gap_three (b : Bad G s) (m : v ∈ s) (u : I ⊆ G.nbr s v)
    (i : G.indep I) (c : I.card = 3) (p : x ∈ gaps G I (G.miss s v))
    (t : J ⊆ G.miss s v) (n : J.card = 3) (j : G.indep J) : x ∈ J := by
  have l := gap_four b m u i (singleton_subset_iff.mpr p) (indep_single G x)
    (by simp [c]) t n j
  simpa using l

def PairOK (G : Graph) (M : Vertices) (x y : ℕ) :=
  ¬G.tri (G.nbr M x ∩ G.nbr M y)

def ApartOK (G : Graph) (M : Vertices) (x y : ℕ) :=
  Thin G (gaps G {x,y} M) ∧
  (∀ P ⊆ gaps G {x,y} M, P.card = 2 → G.indep P →
      ∀ J ⊆ M, J.card = 3 → G.indep J → ¬Disjoint P J) ∧
  (∀ Q ⊆ M, Q.card = 5 → ¬G.tri Q → strikes G {x,y} Q)

theorem pair_flags (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s) (l : x ∈ G.nbr s v)
    (r : y ∈ G.nbr s v) (d : x ≠ y) :
    (G.adj x y → PairOK G (G.miss s v) x y) ∧
    (¬G.adj x y → ApartOK G (G.miss s v) x y) ∧
    (PairOK G (G.miss s v) x y ∨ ApartOK G (G.miss s v) x y) := by
  have p := b.pair_free (mem_filter.mp l).1 (mem_filter.mp r).1 (G.miss_subset s v)
  have q (e : ¬G.adj x y) : ApartOK G (G.miss s v) x y := by
    have h := gap_pair b a m l r d e
    refine ⟨h.1,h.2,?_⟩
    intro Q t c f
    exact b.row_hit m (insert_subset l (singleton_subset_iff.mpr r)) t (indep_pair e)
      f (by simp [d,c])
  exact ⟨p,q,(Classical.em (G.adj x y)).imp p q⟩

end A404254Lean.Term25
