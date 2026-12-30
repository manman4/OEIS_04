import A404254Lean.ChoiceNecessity

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

theorem common_nbr (G : Graph) (s : Vertices) (x y : ℕ) :
    G.nbr (G.nbr s x) y = G.nbr s x ∩ G.nbr s y := by
  ext i
  simp only [nbr,mem_filter,mem_inter]
  tauto

theorem free_pair (a : G.free (insert x s) (k+2)) (b : G.free (insert y s) (k+2)) :
    G.free (insert x (insert y s)) (k+2) ↔
    (G.adj x y → G.free (G.nbr s x ∩ G.nbr s y) k) := by
  have h := (free_insert_iff.mp a).2
  rw [free_insert_iff,and_iff_right b]
  by_cases e : G.adj x y
  · have q : G.nbr (insert y s) x = insert y (G.nbr s x) := by simp [nbr,filter_insert,e]
    rw [q,free_insert_iff,and_iff_right h,common_nbr,imp_iff_right e]
  · have q : G.nbr (insert y s) x = G.nbr s x := by simp [nbr,filter_insert,e]
    simp [q,e,h]

theorem pair_clique (a : G.free (insert x s) 5) (b : G.free (insert y s) 5) :
    G.free (insert x (insert y s)) 5 ↔
    (G.adj x y → ¬G.tri (G.nbr s x ∩ G.nbr s y)) := by
  rw [free_pair a b,free_three_iff]

theorem pair_independent (a : G.alphaLE (insert x s) 3) (b : G.alphaLE (insert y s) 3)
    (hx : x ∉ s) (hy : y ∉ s) (ne' : x ≠ y) :
    G.alphaLE (insert x (insert y s)) 3 ↔
    (¬G.adj x y → ¬G.compl.hasEdge (s \ (G.nbr s x ∪ G.nbr s y))) := by
  have e : (s \ G.nbr s x) ∩ (s \ G.nbr s y) = s \ (G.nbr s x ∪ G.nbr s y) := by
    ext i
    simp only [mem_inter,mem_sdiff,mem_union]
    tauto
  rw [no_independent_four,free_pair (no_independent_four.mp a) (no_independent_four.mp b),
    free_two_iff,comp_nbr_eq hx,comp_nbr_eq hy,e]
  simp [compl,ne']

theorem pair_triangle : G.tri (insert x (insert y s)) ↔
    G.tri s ∨ G.hasEdge (G.nbr s x) ∨ G.hasEdge (G.nbr s y) ∨
    (G.adj x y ∧ (G.nbr s x ∩ G.nbr s y).Nonempty) := by
  rw [tri_insert_iff,tri_insert_iff]
  by_cases e : G.adj x y
  · have q : G.nbr (insert y s) x = insert y (G.nbr s x) := by simp [nbr,filter_insert,e]
    rw [q,edge_insert_iff,common_nbr]
    tauto
  · have q : G.nbr (insert y s) x = G.nbr s x := by simp [nbr,filter_insert,e]
    rw [q]
    tauto

theorem pair_thin : ¬G.tri (insert x (insert y s)) ↔
    ¬G.tri s ∧ G.indep (G.nbr s x) ∧ G.indep (G.nbr s y) ∧
      (G.adj x y → ¬(G.nbr s x ∩ G.nbr s y).Nonempty) := by
  rw [pair_triangle,indep_no_edge,indep_no_edge]
  tauto

end A404254Lean.Graph
