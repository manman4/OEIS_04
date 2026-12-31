import A404254Lean.Term25.Fourteen
import A404254Lean.Term25.Enumeration

/-! Small independent checks of the initial catalogue and its regression examples. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s : Vertices}

noncomputable def pairEdges (G : Graph) (s : Vertices) :=
  (s.powersetCard 2).filter G.hasEdge

theorem empty_edges : pairEdges G s = ∅ ↔ G.indep s := by
  constructor
  · intro h i l j r e
    have inside : ({i,j} : Vertices) ∈ pairEdges G s :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,l,r],by simp [ne e]⟩,
        i,by simp,j,by simp,e⟩
    rw [h] at inside
    exact notMem_empty _ inside
  intro h
  apply eq_empty_iff_forall_notMem.mpr
  intro A t
  obtain ⟨u,i,l,j,r,e⟩ := mem_filter.mp t
  have p := (mem_powersetCard.mp u).1
  exact h (p l) (p r) e

theorem full_edges : pairEdges G s = s.powersetCard 2 ↔ G.clique s := by
  constructor
  · intro h i l j r d
    have u : ({i,j} : Vertices) ∈ pairEdges G s := by
      rw [h]
      exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,l,r],by simp [d]⟩
    obtain ⟨x,a,y,b,e⟩ := (mem_filter.mp u).2
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      first | exact e | exact G.symm e | exact (ne e rfl).elim
  intro h
  apply filter_true_of_mem
  intro A u
  obtain ⟨p,c⟩ := mem_powersetCard.mp u
  obtain ⟨i,j,d,rfl⟩ := card_eq_two.mp c
  exact ⟨i,by simp,j,by simp,h (p (by simp)) (p (by simp)) d⟩

theorem small_level (k : s.card ≤ 8) :
    RFamily G s ↔ ∀ A ⊆ s, A.card = 4 →
      1 ≤ (pairEdges G A).card ∧ (pairEdges G A).card ≤ 5 := by
  constructor
  · intro h A u c
    have l : (pairEdges G A).card ≠ 0 := by
      intro e
      have := h.alpha A u (empty_edges.mp (card_eq_zero.mp e))
      omega
    have p : pairEdges G A ⊆ A.powersetCard 2 := filter_subset ..
    have g : (A.powersetCard 2).card = 6 := by rw [card_powersetCard,c]; rfl
    have r : (pairEdges G A).card < 6 := by
      by_contra! e
      have := h.free A u (full_edges.mp (eq_of_subset_of_card_le p (by rw [g]; exact e)))
      omega
    omega
  intro h
  constructor
  · apply free_iff.mpr
    rintro ⟨A,u,c,i⟩
    have l := (h A u c).2
    rw [full_edges.mpr i,card_powersetCard,c] at l
    exact (by decide : ¬Nat.choose 4 2 ≤ 5) l
  · apply alpha_iff.mpr
    rintro ⟨A,u,c,i⟩
    have l := (h A u c).1
    rw [empty_edges.mpr i,card_empty] at l
    omega
  intro x m
  have := G.card_nbr_add_miss m
  omega

/-- These finite formulas quantify over all vertex labels 0 through 7. -/
def chordEdge (x y : Fin 8) : Bool :=
  decide ((y.val + 8 - x.val) % 8 ∈ ([1,4,7] : List ℕ))

set_option maxHeartbeats 1000000 in
theorem chord_no_triangle : ∀ x y z : Fin 8, chordEdge x y → chordEdge x z → ¬chordEdge y z := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem chord_no_four : ∀ w x y z : Fin 8, w < x → x < y → y < z →
    chordEdge w x ∨ chordEdge w y ∨ chordEdge w z ∨ chordEdge x y ∨ chordEdge x z ∨ chordEdge y z := by
  decide +kernel

def squareEdge (x y : Fin 8) : Bool :=
  decide (x.val / 4 = y.val / 4 ∧ (x.val + y.val) % 2 = 1)

theorem two_squares : ∀ x y : Fin 8, x ∈ ([0,2,4,6] : List (Fin 8)) →
    y ∈ ([0,2,4,6] : List (Fin 8)) → ¬squareEdge x y := by decide +kernel

end A404254Lean.Term25
