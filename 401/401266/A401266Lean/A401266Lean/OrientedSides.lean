import A401266Lean.BothSides

/-! Distinguish the side containing the chosen triple. The base is the other side together with the two roots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

def Oriented (V : Points) (H : Family) (a b c d : ℕ) (A C : Points) : Prop :=
  Sides V H a b c d A C ∨ Sides V H a b c d C A

def base (a b : ℕ) (C : Points) : Points := insert a (insert b C)

namespace Oriented
variable (o : Oriented V H a b c d A C)
include o

theorem flip : Oriented V H a b c d C A := Or.symm o
theorem frame : SquareFrame V H a b c d := o.elim Sides.toSquareFrame Sides.toSquareFrame
theorem dis : Disjoint A C := o.elim Sides.dis (fun s => s.dis.symm)
theorem parts : A ∪ C = V \ {a,b} := o.elim Sides.eq (fun s => (union_comm _ _).trans s.eq)
theorem sub : A ⊆ V \ {a,b} := o.elim Sides.left_sub Sides.right_sub
theorem inside : A ⊆ V := o.sub.trans sdiff_subset
theorem sizes : (A.card = 11 ∧ C.card = 10) ∨ (A.card = 10 ∧ C.card = 11) :=
  o.elim (fun s => Or.inl ⟨s.cx,s.cy⟩) (fun s => Or.inr ⟨s.cy,s.cx⟩)

theorem base_eq : base a b C = V \ A := by
  have ha : a ∈ V := sdiff_subset o.frame.left
  have hb : b ∈ V := sdiff_subset o.frame.right
  have sub := o.sub
  have sep := disjoint_left.mp o.dis
  ext z
  have eq := Finset.ext_iff.mp o.parts z
  simp only [base,mem_insert,mem_union,mem_sdiff,mem_singleton] at eq ⊢
  grind

theorem base_size : (base a b C).card = C.card + 2 := by
  have na : a ∉ C := fun h => (mem_sdiff.mp (o.flip.sub h)).2 (by simp)
  have nb : b ∉ C := fun h => (mem_sdiff.mp (o.flip.sub h)).2 (by simp)
  rw [base,card_insert_of_notMem (by simp [o.frame.ne,na]),card_insert_of_notMem nb]

theorem base_blocks (h : System V H) : restrict H (base a b C) = restrict H C := by
  rw [o.base_eq]
  exact o.elim (fun s => (s.complements h).1) (fun s => (s.complements h).2)

theorem base_alpha (h : System V H) (hc : alpha C (restrict H C) = 6)
    (ha : alpha V H ≤ 8) : alpha (base a b C) (restrict H (base a b C)) = 8 := by
  apply le_antisymm
  · rw [o.base_eq]
    exact (alpha_restrict_le sdiff_subset).trans ha
  obtain ⟨S,ss,fs,cs⟩ := alpha_attained (h.restrictTo C)
  have na : a ∉ S := fun e => (mem_sdiff.mp (o.flip.sub (ss e))).2 (by simp)
  have nb : b ∉ S := fun e => (mem_sdiff.mp (o.flip.sub (ss e))).2 (by simp)
  have sub : base a b S ⊆ base a b C := insert_subset_insert _ (insert_subset_insert _ ss)
  have free : Free (restrict H (base a b C)) (base a b S) := by
    rw [o.base_blocks h]
    intro p hp sp
    apply fs _ hp
    intro z hz
    have nz := (mem_sdiff.mp (o.flip.sub ((mem_restrict.mp hp).2 hz))).2
    have hz' := sp hz
    simp only [base,mem_insert,mem_singleton] at nz hz'
    tauto
  have le := le_alpha sub free
  rw [base,card_insert_of_notMem (by simp [o.frame.ne,na]),card_insert_of_notMem nb,cs,hc] at le
  exact le

end Oriented

end A401266Lean
