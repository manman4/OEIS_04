import A404254Lean.RingColors

namespace A404254Lean.Graph.Pages
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b : ℕ} {x : ℕ → ℕ}
variable (p : G.Pages s a b I O)
include p

/-- A triangle-free four-set must have an edge covered by a color
different from any one prescribed color. -/
theorem otherColor {U : Vertices} (sub : U ⊆ O) (off : Disjoint U (G.nbr O b))
    (thin : ¬G.tri U) (size : U.card = 4) (d : ℕ) :
    ∃ i ∈ I, i ≠ d ∧ G.hasEdge (G.nbr U i) := by
  have t := (p.threeFour sub off thin).2 size
  by_contra! h
  have a : G.colors I U ⊆ {d} := by
    intro i e
    obtain ⟨m,k⟩ := mem_filter.mp e
    exact mem_singleton.mpr (Classical.byContradiction fun u => h i m u k)
  have := card_le_card a
  rw [card_singleton] at this
  omega

theorem pairColor (c : G.compl.CycleOrder O 6 x) (r : G.nbr O b = {x 2,x 3})
    {u v : ℕ} (z : u = 0 ∧ v = 1 ∨ u = 6 ∧ v = 0) (d : ℕ) :
    ∃ i ∈ I, i ≠ d ∧ G.hasEdge (G.nbr ({x 4,x 5} ∪ {x u,x v}) i) := by
  have u6 : u ≤ 6 := by omega
  have v6 : v ≤ 6 := by omega
  have ne' : ∀ j ≤ 6, ∀ k ≤ 6, j ≠ k → x j ≠ x k :=
    fun j a' k b' e t => e (c.inj j a' k b' t)
  have n4 := c.mem 4 (by decide)
  have n5 := c.mem 5 (by decide)
  have nu := c.mem u u6
  have nv := c.mem v v6
  apply p.otherColor _ _ _ _ d
  · simp [insert_subset_iff,n4,n5,nu,nv]
  · rw [r]
    apply disjoint_left.mpr
    intro y m n
    simp only [mem_union,mem_insert,mem_singleton] at m n
    rcases m with (rfl|rfl)|(rfl|rfl) <;> rcases n with n|n <;>
      have := c.inj _ (by omega) _ (by omega) n <;> omega
  · exact no_tri_union (indep_pair (by rw [c.original (by decide) (by decide)]; decide))
      (indep_pair (by rw [c.original u6 v6]; omega))
  · have w : Disjoint ({x 4,x 5} : Vertices) {x u,x v} := by
      apply disjoint_left.mpr
      intro y m n
      simp only [mem_insert,mem_singleton] at m n
      rcases m with rfl|rfl <;> rcases n with n|n <;>
        have := c.inj _ (by omega) _ (by omega) n <;> omega
    rw [card_union_of_disjoint w]
    simp [ne' 4 (by decide) 5 (by decide) (by decide),ne' u u6 v v6 (by omega)]

theorem diff01 (c : G.compl.CycleOrder O 6 x) (r : G.nbr O b = {x 2,x 3})
    (l : G.nbr O a = {x 0,x 1}) (h : G.hits O 5) {d : ℕ}
    (m : d ∈ I) (e : G.adj d (x 0)) (f : G.adj d (x 1)) : False := by
  obtain ⟨i,w,t,g⟩ := p.pairColor c r (u:=0) (v:=1) (by decide) d
  apply indep_no_edge.mp _ g
  apply indep_sub _ (indep_pair (show ¬G.adj (x 4) (x 5) by
    rw [c.original (by decide) (by decide)]; decide))
  intro y q
  obtain ⟨b',iy⟩ := mem_filter.mp q
  rcases mem_union.mp b' with k|k
  · exact k
  rcases mem_insert.mp k with rfl|k
  · exact False.elim (t ((p.sideUnique h (v:=x 0) (by simp [l])).equal w iy m e))
  rw [mem_singleton.mp k] at iy
  exact False.elim (t ((p.sideUnique h (v:=x 1) (by simp [l])).equal w iy m f))

end A404254Lean.Graph.Pages
