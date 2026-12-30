import A404254Lean.IcoChart

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

theorem oppTwice (h : i ∈ base) : opposite (opposite i) = i :=
  (symmetries ⟨i,mem_range.mp h⟩ ⟨i,mem_range.mp h⟩).2.2.1

theorem oppNe (h : i ∈ base) : opposite i ≠ i :=
  (wheel_table ⟨i,mem_range.mp h⟩ ⟨i,mem_range.mp h⟩).2.1

theorem oppAdj (h : i ∈ base) (n : j ∈ base) :
    I.adj (opposite i) (opposite j) ↔ I.adj i j := by
  have eq : ico (opposite i) (opposite j) = ico i j :=
    (symmetries ⟨i,mem_range.mp h⟩ ⟨j,mem_range.mp n⟩).2.2.2.2.2
  change ico _ _ = true ↔ ico _ _ = true
  rw [eq]

theorem oppPartition (h : i ∈ base) (n : j ∈ base) :
    (j ≠ i ∧ ¬I.adj i j) ↔ j = opposite i ∨ I.adj (opposite i) j :=
  (wheel_table ⟨i,mem_range.mp h⟩ ⟨j,mem_range.mp n⟩).2.2.1

theorem oppRelabel : Relabel I I base opposite := by
  refine ⟨?_,fun _ h _ n => oppAdj h n⟩
  intro i h j n eq
  exact (oppTwice h).symm.trans ((congrArg opposite eq).trans (oppTwice n))

namespace Chart
variable (r : G.Chart s f)
include r

theorem oppositeEdges (h : i ∈ base) (n : j ∈ base) :
    G.adj (f (opposite i)) (f (opposite j)) ↔ G.adj (f i) (f j) := by
  rw [r.chartEdge (anti_mem h) (anti_mem n),r.chartEdge h n,oppAdj h n]

theorem splitPoles (h : i ∈ base) (m : x ∈ s) :
    (x ≠ f i ∧ ¬G.adj (f i) x) ↔ x = f (opposite i) ∨ G.adj (f (opposite i)) x := by
  obtain ⟨j,n,rfl⟩ := r.indexOf m
  rw [ne_eq,r.labelEq n h,r.chartEdge h n,r.labelEq n (anti_mem h),r.chartEdge (anti_mem h) n]
  exact oppPartition h n

theorem closedPartition (h : i ∈ base) :
    let A := insert (f i) (G.nbr s (f i))
    let B := insert (f (opposite i)) (G.nbr s (f (opposite i)))
    Disjoint A B ∧ A ∪ B = s := by
  intro A B
  have u : A ⊆ s := insert_subset (r.onBase h) (nbr_subset ..)
  have v' : B ⊆ s := insert_subset (r.onBase (anti_mem h)) (nbr_subset ..)
  have part (x) (m : x ∈ s) : x ∉ A ↔ x ∈ B := by
    simp only [A,B,mem_insert,nbr,mem_filter,m,true_and,not_or]
    exact r.splitPoles h m
  refine ⟨disjoint_left.mpr (fun {x} m n => (part _ (v' n)).mpr n m),
    Subset.antisymm (union_subset u v') ?_⟩
  intro y l
  exact mem_union.mpr (or_iff_not_imp_left.mpr (part y l).mp)

end Chart
end A404254Lean.Graph
