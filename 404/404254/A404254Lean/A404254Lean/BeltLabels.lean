import A404254Lean.OuterRing
import A404254Lean.Icosahedron

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

namespace Belt
variable (r : G.Belt s p a b)
include r

theorem separated (h : i ≤ 4) (k' : j ≤ 4) : a i ≠ b j := by
  intro e
  exact (r.outer k').2.2.2 (e ▸ (r.inner h).2)

theorem skipTwo (h : i ≤ 4) : b i ≠ b (step5 (step5 i)) := by
  intro e
  have m := stepBound i
  have l : G.adj (a (step5 (step5 i))) (b i) := by
    rw [e]
    exact (r.outer (stepBound _)).2.1
  have d : b i ∈ G.nbr s (a (step5 i)) ∩ G.nbr s (a (step5 (step5 i))) :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨(r.outer h).1,(r.outer h).2.2.1⟩,mem_filter.mpr ⟨(r.outer h).1,l⟩⟩
  rw [(r.other _ m).2,mem_insert,mem_singleton] at d
  exact ne (r.outerStep h) (d.resolve_left (r.other _ h).1)

theorem distinctB (h : i ≤ 4) (m : j ≤ 4) (e : b i = b j) : i = j := by
  have q' : i = j ∨ j = step5 i ∨ i = step5 j ∨
      j = step5 (step5 i) ∨ i = step5 (step5 j) := by unfold step5; omega
  rcases q' with d|d|d|d|d
  · exact d
  · exact False.elim (ne (r.outerStep h) (e.trans (congrArg b d)))
  · exact False.elim (ne (r.outerStep m) (e.symm.trans (congrArg b d)))
  · exact False.elim (r.skipTwo h (e.trans (congrArg b d)))
  exact False.elim (r.skipTwo m (e.symm.trans (congrArg b d)))

theorem lastPole : ∃ q ∈ s, q ≠ p ∧ (∀ i ≤ 4, q ≠ a i) ∧ (∀ i ≤ 4, q ≠ b i) := by
  let U := insert p ((range 5).image a ∪ (range 5).image b)
  have h : U.card ≤ 11 := by
    have t := card_insert_le p ((range 5).image a ∪ (range 5).image b)
    have d := card_union_le ((range 5).image a) ((range 5).image b)
    have m : ((range 5).image a).card ≤ 5 := card_image_le.trans (card_range 5).le
    have n : ((range 5).image b).card ≤ 5 := card_image_le.trans (card_range 5).le
    unfold U
    omega
  have v : ¬s ⊆ U := fun sub => by
    have c := card_le_card sub
    rw [r.g.size] at c
    omega
  obtain ⟨q,m,n⟩ := not_subset.mp v
  refine ⟨q,m,fun e => n (by simp [U,e]),?_,?_⟩
  · intro i d e
    exact n (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr
      (Nat.lt_succ_of_le d),e.symm⟩)))
  intro i d e
  exact n (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr
    (Nat.lt_succ_of_le d),e.symm⟩)))

end Belt

/-- In the twelve-label model, the vertex opposite a i has label i+5. -/
def icoLabels (p q : ℕ) (a b : ℕ → ℕ) (i : ℕ) :=
  if i < 5 then a i else if i < 10 then b ((i+2)%5) else if i = 10 then p else q

structure Frame (G : Graph) (s : Vertices) (p q : ℕ) (a b : ℕ → ℕ) : Prop extends G.Belt s p a b where
  last : q ∈ s
  poles : q ≠ p
  qa : ∀ i ≤ 4, q ≠ a i
  qb : ∀ i ≤ 4, q ≠ b i

end A404254Lean.Graph
