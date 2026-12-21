import A401266Lean.PairPool

/-! The same three-row condition applies in both directions between an old pair and a new pair, including when the last point is the singleton. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SevenOutside
variable {W p q I : Points} {D : Family} (g : SevenOutside V T H D W)
    (h : System V H) (hs : T ⊆ V) (ha : alpha V H ≤ 8)
include g h hs ha

theorem cross_test (hp : p ∈ D) (hx : x ∈ p) (hy : y ∈ W) (ny : y ∉ p)
    (hi : I ∈ targets T (restrict H T) 7) : rowHit (row H T) {x,y} I := by
  have ne : x ≠ y := fun e => ny (e ▸ hx)
  have size : ({x,y} : Points).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  have sub : ({x,y} : Points) ⊆ W := insert_subset (g.pairs.sub _ hp hx)
    (singleton_subset_iff.mpr hy)
  rcases g.tests h hs ha sub (Or.inl size.le) (by rw [size]; exact hi) with r|l
  · exact r
  obtain ⟨u,hu,su,_⟩ := l
  have eq := eq_of_subset_of_card_le su (by rw [size,g.pairs.size u hu])
  exact (g.no_cross hp hx ny (eq ▸ hu)).elim

theorem three_test (hp : p ∈ D) (hy : y ∈ W) (ny : y ∉ p)
    (hi : I ∈ targets T (restrict H T) 6) :
    rowHit (row H T) (insert y p) I ∨ ∃ z ∈ I, p ∈ row H (V \ T) z := by
  have size : (insert y p).card = 3 := by rw [card_insert_of_notMem ny,g.pairs.size _ hp]
  have test : tested15 D (insert y p) := Or.inr (Or.inl ⟨size,p,hp,subset_insert _ _⟩)
  rcases g.tests h hs ha (insert_subset hy (g.pairs.sub _ hp)) test (by rw [size]; exact hi)
    with r|⟨u,hu,su,e⟩
  · exact Or.inl r
  · exact Or.inr (g.pair_and_point hp hu su ▸ e)

theorem four_test (hp : p ∈ D) (hq : q ∈ D) (ne : p ≠ q)
    (hi : I ∈ targets T (restrict H T) 5) :
    rowHit (row H T) (p ∪ q) I ∨ ∃ z ∈ I, p ∈ row H (V \ T) z ∨ q ∈ row H (V \ T) z := by
  have size : (p ∪ q).card = 4 := by
    rw [card_union_of_disjoint (show Disjoint p q from g.pairs.sep hp hq ne),
      g.pairs.size _ hp,g.pairs.size _ hq]
  have test : tested15 D (p ∪ q) := Or.inr (Or.inr ⟨p,hp,q,hq,rfl⟩)
  rcases g.tests h hs ha (union_subset (g.pairs.sub _ hp) (g.pairs.sub _ hq)) test
      (by rw [size]; exact hi) with r|⟨u,hu,su,z,hz,e⟩
  · exact Or.inl r
  · refine Or.inr ⟨z,hz,?_⟩
    rcases g.two_pairs hp hq hu su with rfl|rfl
    · exact Or.inl e
    · exact Or.inr e

end SevenOutside

end A401266Lean
