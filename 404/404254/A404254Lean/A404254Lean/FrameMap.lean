import A404254Lean.BeltLabels

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
namespace Frame
variable (r : G.Frame s p q a b)
include r

theorem labelMem (_m : i ∈ base) : icoLabels p q a b i ∈ s := by
  unfold icoLabels
  split
  · exact (r.inner (by omega)).1
  split
  · exact (r.outer (by omega)).1
  split
  · exact r.center
  exact r.last

theorem labelInj : Set.InjOn (icoLabels p q a b) ↑base := by
  intro i m j n e
  have hi : i < 12 := mem_range.mp m
  have hj : j < 12 := mem_range.mp n
  have ai : ∀ k ≤ 4, p ≠ a k := fun _ h => ne (r.inner h).2
  have bi : ∀ k ≤ 4, p ≠ b k := fun _ h => (r.other _ h).1.symm
  have as' := fun k l (h : k ≤ 4) (d : l ≤ 4) => r.separated h d
  unfold icoLabels at e
  split at e
  · split at e
    · exact r.ring.inj _ (by omega) _ (by omega) e
    split at e
    · exact False.elim (as' _ _ (by omega) (by omega) e)
    split at e
    · exact False.elim (ai _ (by omega) e.symm)
    exact False.elim (r.qa _ (by omega) e.symm)
  split at e
  · split at e
    · exact False.elim (as' _ _ (by omega) (by omega) e.symm)
    split at e
    · have d := r.distinctB (by omega) (by omega) e
      omega
    split at e
    · exact False.elim (bi _ (by omega) e.symm)
    exact False.elim (r.qb _ (by omega) e.symm)
  split at e
  · split at e
    · exact False.elim (ai _ (by omega) e)
    split at e
    · exact False.elim (bi _ (by omega) e)
    split at e
    · omega
    exact False.elim (r.poles e.symm)
  split at e
  · exact False.elim (r.qa _ (by omega) e)
  split at e
  · exact False.elim (r.qb _ (by omega) e)
  split at e
  · exact False.elim (r.poles e)
  omega

theorem labelAll : base.image (icoLabels p q a b) = s :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => r.labelMem h)
    (by rw [card_image_of_injOn r.labelInj,r.g.size,base,card_range])

end Frame
end A404254Lean.Graph
