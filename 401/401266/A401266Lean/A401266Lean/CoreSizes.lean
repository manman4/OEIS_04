import A401266Lean.BlockAddition

/-! The five rows of the core-size table follow from the sum of the three internal degrees. The choice of the block in each representative is separate. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

def coreSet (a b : ℕ) (C D : Points) := base a b C ∪ D

namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o

theorem separate (sd : D ⊆ A) : Disjoint (base a b C) D := by
  rw [o.base_eq]
  exact sdiff_disjoint.mono_right sd

theorem core_sub (sd : D ⊆ A) : coreSet a b C D ⊆ V := by
  rw [coreSet,o.base_eq]
  exact union_subset sdiff_subset (sd.trans o.inside)

theorem outside : V \ coreSet a b C D = A \ D := by
  have := o.inside
  rw [coreSet,o.base_eq]
  ext; simp; grind

include h hv hc

theorem core_count (hd : D ∈ restrict H A) :
    (coreSet a b C D).card = C.card + 5 ∧
    (restrict H (coreSet a b C D)).card =
      (restrict H C).card + 1 + 3 * (12 - A.card) + ∑ x ∈ D, degree (restrict H A) x := by
  obtain ⟨hd,sd⟩ := mem_restrict.mp hd
  have sep := o.separate sd
  have size := h.triple _ hd
  rw [coreSet,card_union_of_disjoint sep,o.base_size,size,h.add_block hd sep,o.base_blocks h]
  have eq := sum_congr (s₁ := D) (s₂ := D) rfl (fun _ hx => o.base_row h hv hc (sd hx))
  rw [sum_add_distrib,sum_const,size] at eq
  rw [eq,← Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem core_table (hd : D ∈ restrict H A) :
    let n := (coreSet a b C D).card
    let m := (restrict H (coreSet a b C D)).card
    let k := (restrict H C).card
    let t := ∑ x ∈ D, degree (restrict H A) x
    (A.card = 10 → k = 12 → t = 3 → n = 16 ∧ m = 22) ∧
    (A.card = 11 → k = 8 → t = 5 → n = 15 ∧ m = 17) ∧
    (A.card = 10 → k = 11 → t = 4 → n = 16 ∧ m = 22) ∧
    (A.card = 10 → k = 11 → t = 5 → n = 16 ∧ m = 23) ∧
    (A.card = 10 → k = 11 → t = 6 → n = 16 ∧ m = 24) := by
  obtain ⟨en,em⟩ := o.core_count h hv hc hd
  have := o.sizes
  dsimp only
  omega

end Oriented

end A401266Lean
