import A404254Lean.Term25.Family
import A404254Lean.PairDegrees

/-! Local tests for restoring a maximum-degree vertex. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {T : Graph} {s : Vertices} {x y v : ℕ}

def Top (T : Graph) (s : Vertices) (v : ℕ) :=
  Cap T s (T.nbr s v).card

theorem self_nbr (T : Graph) (s : Vertices) (v : ℕ) :
    T.nbr (insert v s) v = T.nbr s v := by simp [nbr,filter_insert,T.loop]

theorem top_test (o : v ∉ s) :
    Top T (insert v s) v ↔ Cap T s (T.nbr s v).card ∧
      ∀ i ∈ T.nbr s v, (T.nbr s i).card < (T.nbr s v).card := by
  unfold Top
  rw [self_nbr]
  constructor
  · intro h
    have c (i) (m : i ∈ s) := h i (mem_insert_of_mem m)
    constructor
    · intro i m
      have l := c i m
      rw [degree_at_insert T o] at l
      omega
    intro i m
    have l := c i (mem_filter.mp m).1
    rw [degree_at_insert T o,if_pos (mem_filter.mp m).2] at l
    exact l
  rintro ⟨a,b⟩ i m
  rcases mem_insert.mp m with rfl|u
  · rw [self_nbr]
  rw [degree_at_insert T o]
  split
  · exact b _ (mem_filter.mpr ⟨u,by assumption⟩)
  exact a _ u

theorem new_edge_test (T : Graph) (s : Vertices) (v : ℕ) :
    (∀ i ∈ T.nbr (insert v s) v, (T.nbr (T.nbr (insert v s) v) i).card ≤ 1) ↔
    Cap T (T.nbr s v) 1 := by rw [self_nbr]; rfl

theorem old_edge_test (o : v ∉ s) (m : x ∈ s) (p : y ∈ T.nbr s x)
    (a : AtMostOne T s) :
    (T.nbr (T.nbr (insert v s) x) y).card ≤ 1 ↔
      (T.adj v x → T.adj v y → T.nbr (T.nbr s x) y = ∅) := by
  have b := a x m y p
  have k : T.nbr (insert v s) x = if T.adj v x then insert v (T.nbr s x) else T.nbr s x := by
    simp only [nbr,filter_insert,show T.adj x v ↔ T.adj v x from flip]
  rw [k]
  by_cases i : T.adj v x
  · rw [if_pos i,degree_at_insert T (show v ∉ T.nbr s x from fun h => o (mem_filter.mp h).1)]
    by_cases j : T.adj v y
    · simp [i,j]
    simp [i,j,b]
  simp [i,b]

theorem new_indep_test (o : v ∉ s) (a : T.alphaLE s 4) :
    T.alphaLE (insert v s) 4 ↔ T.compl.free (s \ T.nbr s v) 4 := by
  have e (U : Vertices) : T.alphaLE U 4 ↔ T.compl.free U 5 :=
    ⟨compl_free,fun h V sub i => Nat.le_of_lt_succ (h _ sub (clique_compl_iff.mpr i))⟩
  rw [e,free_insert_iff,comp_nbr_eq o,and_iff_right ((e s).mp a)]

end A404254Lean.Term25
