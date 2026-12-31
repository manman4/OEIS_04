import A404254Lean.Term25.LastWalk

/-! The final finite exclusion is formulated on two parts of size twelve.
There is no center vertex in the test, and no assumption about earlier terms. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s : Vertices} {v : ℕ}

structure LastStart (G : Graph) (H M I J : Vertices) (x : ℕ) : Prop where
  frame : Frame G H M
  noFour : G.alphaLE (H ∪ M) 3
  regular : ∀ z ∈ H, (G.nbr H z).card + (G.nbr M z).card = 12 ∧
    5 ≤ (G.nbr M z).card ∧ (G.nbr M z).card ≤ 9
  triples : ∀ A ⊆ H, G.indep A → A.card = 3 → FullTriple G M A (G.nbr M)
  left : I ⊆ H
  right : J ⊆ H
  separate : Disjoint I J
  first : G.indep I
  second : G.indep J
  sizes : I.card = 3 ∧ J.card = 3
  cheapest : x ∈ I ∧ ∀ y ∈ H, (G.nbr M x).card ≤ (G.nbr M y).card
  fits : (∀ y ∈ J, FitsAll G M I y) ∧ (∀ y ∈ I, FitsAll G M J y) ∧
    ∀ y ∈ H \ (I ∪ J), FitsAll G M I y ∧ FitsAll G M J y
  weight : Term25.weight G M I + Term25.weight G M J + 6 * (G.nbr M x).card ≤ G.supply M M 13

def LastEmpty := ∀ G H M I J x, LastStart G H M I J x →
  ∃ key, ByWeight G H M key ∧ ∀ xs : List ℕ, xs.length = 6 →
    ¬Walk key (WeightedStep G H M) 0 (H \ (I ∪ J)) xs

theorem last_excluded (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s) (test : LastEmpty) :
    False := by
  have w := frame b a n d m
  have j := (mem_filter.mp m).1
  have cost := total d j
  obtain ⟨x,_,I,u,J,p,k,t,i,g,r,h,l⟩ := cheapest w.inside w.size (G.miss s v)
  have sub : G.nbr s v ∪ G.miss s v ⊆ s.erase v :=
    union_subset (link_sub ..) (fun _ e => mem_erase.mpr ⟨(mem_filter.mp e).2.1,(mem_filter.mp e).1⟩)
  have init : LastStart G (G.nbr s v) (G.miss s v) I J x := by
    refine ⟨w,alpha_sub sub (others d n f m).1,?_,fun _ e o q => full b a n d f m e o q,
      u,p,r,i,g,⟨k,t⟩,⟨h,l⟩,both_blocks b a n d f m u i p g r,
      (two_triples u p r k t w.size cost l).1⟩
    intro z e
    obtain ⟨q,_,lower,upper⟩ := row_weight b d n f m e
    exact ⟨q,lower,upper⟩
  obtain ⟨key,sort,empty⟩ := test G _ _ I J x init
  have size : (G.nbr s v \ (I ∪ J)).card = 6 := by
    rw [card_sdiff_of_subset (union_subset u p),card_union_of_disjoint r,k,t,w.size]
  obtain ⟨xs,e,q⟩ := w.weighted cost (show G.nbr s v \ (I ∪ J) ⊆ G.nbr s v from sdiff_subset) sort
  exact empty xs (e.trans size) q

theorem no_band (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (direct : DirectEmpty) (avoid : AvoidEmpty) (last : LastEmpty) :
    False := by
  obtain ⟨v,m⟩ := card_pos.mp (parity d n).1
  exact last_excluded b a n d (unavoidable_of_tests b a n d direct avoid) m last

/-- All three order-twelve exclusions are separate finite hypotheses.
The degree upper bound is a prerequisite from the high branches. -/
theorem no_small_maximum (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (cap : Cap G s 13) (sixteen : EmptySixteen) (low : OutsideTests)
    (direct : DirectEmpty) (avoid : AvoidEmpty) (last : LastEmpty) : False := by
  have hi : Cap G s 14 := fun _ j => (cap _ j).trans (by decide)
  exact no_band b a n (fun _ j => ⟨b.degree_twelve a hi n sixteen low j,cap _ j⟩)
    direct avoid last

end A404254Lean.Term25
