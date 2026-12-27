import A404152Lean.Scaling
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs

/-! A new point spoiling a good positive set must be a difference
of two subset sums. This is used for both parity and finite extension. -/

namespace A404152Lean
open Finset
variable {A B C : Finset ℤ} {x d : ℤ}

theorem Positive.subset (p : Positive A) (s : B ⊆ A) : Positive B :=
  fun _ i => p _ (s i)

theorem Positive.sum_pos (p : Positive A) (u : A.Nonempty) : 0 < A.sum id :=
  Finset.sum_pos (fun x hx => p x hx) u

theorem Positive.sum_bounds (p : Positive A) (s : B ⊆ A) :
    0 ≤ B.sum id ∧ B.sum id ≤ A.sum id :=
  ⟨sum_nonneg (fun x hx => (p x (s hx)).le),
    sum_le_sum_of_subset_of_nonneg s (fun x hx _ => (p x hx).le)⟩

theorem Good.equal_card (g : Good A) (p : Positive A) (s : B ⊆ A) (t : C ⊆ A)
    (e : B.sum id = C.sum id) : B.card = C.card := by
  rcases B.eq_empty_or_nonempty with rfl | u <;>
    rcases C.eq_empty_or_nonempty with rfl | v
  · rfl
  · exact (((p.subset t).sum_pos v).ne (by simpa using e)).elim
  · exact (((p.subset s).sum_pos u).ne' (by simpa using e)).elim
  · exact g s t u v e

private theorem erase_sub (s : B ⊆ insert x A) : B.erase x ⊆ A := by
  intro y hy
  exact (mem_insert.mp (s (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1

private theorem sum_remove (B : Finset ℤ) (x : ℤ) :
    B.sum id = (B.erase x).sum id + if x ∈ B then x else 0 := by
  by_cases b : x ∈ B
  · rw [if_pos b]; exact (sum_erase_add _ _ b).symm
  · simp [b]

theorem Good.new_difference (g : Good A) (p : Positive A) (bad : ¬ Good (insert x A)) :
    ∃ B ⊆ A, ∃ C ⊆ A, x = B.sum id - C.sum id := by
  by_contra no
  apply bad
  intro B C s t _ _ e
  have l := erase_sub s
  have r := erase_sub t
  rw [sum_remove B x,sum_remove C x] at e
  by_cases u : x ∈ B <;> by_cases v : x ∈ C <;> simp only [u,v,if_true,if_false] at e
  · have c := g.equal_card p l r (by omega)
    have i := card_pos.mpr (show B.Nonempty from ⟨x,u⟩)
    have j := card_pos.mpr (show C.Nonempty from ⟨x,v⟩)
    rw [card_erase_of_mem u,card_erase_of_mem v] at c
    omega
  · exact (no ⟨_,r,_,l,by omega⟩).elim
  · exact (no ⟨_,l,_,r,by omega⟩).elim
  · rw [erase_eq_of_notMem u] at l e
    rw [erase_eq_of_notMem v] at r e
    exact g.equal_card p l r (by omega)

theorem Good.new_dvd (g : Good A) (p : Positive A)
    (bad : ¬ Good (insert x A)) (dv : ∀ y ∈ A, d ∣ y) : d ∣ x := by
  obtain ⟨B,s,C,t,e⟩ := g.new_difference p bad
  rw [e]
  exact dvd_sub (dvd_sum fun _ i => dv _ (s i)) (dvd_sum fun _ i => dv _ (t i))

theorem Good.new_bound (g : Good A) (p : Positive A)
    (bad : ¬ Good (insert x A)) : |x| ≤ A.sum id := by
  obtain ⟨B,s,C,t,e⟩ := g.new_difference p bad
  obtain ⟨l,u⟩ := p.sum_bounds s
  obtain ⟨r,v⟩ := p.sum_bounds t
  exact abs_le.mpr (by omega)

theorem Good.add_odd (g : Good A) (p : Positive A)
    (even : ∀ y ∈ A, 2 ∣ y) (odd : x % 2 = 1) : Good (insert x A) := by
  by_contra bad
  have := g.new_dvd p bad even
  omega

end A404152Lean
