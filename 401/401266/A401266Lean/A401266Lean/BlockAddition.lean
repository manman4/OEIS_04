import A401266Lean.SideHoles

/-! For a block D in a restriction, all other triples meeting D meet it in just one point. Count them by their rows on the complement. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

namespace System
variable (h : System V H)
include h

theorem only_block (hd : D ∈ H) : restrict H D = {D} := by
  ext t
  rw [mem_restrict,mem_singleton]
  exact ⟨fun ht => eq_of_subset_of_card_le ht.2 (by rw [h.triple t ht.1,h.triple D hd]),
    by rintro rfl; exact ⟨hd,Subset.rfl⟩⟩

theorem block_row_count (hd : D ∈ H) (hx : x ∈ D) :
    (row H (V \ D) x).card + 1 = degree H x := by
  have hd' := h.only_block hd
  have none : D.erase x \ neighbors H V x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy,no⟩ := mem_sdiff.mp hy
    obtain ⟨ne,yd⟩ := mem_erase.mp hy
    exact no ((h.neighbor_iff ne).mpr ⟨D,hd,hx,yd⟩)
  have eq := h.row_balance (h.inside D hd) hx
  have one : degree ({D} : Family) x = 1 := by
    unfold degree
    rw [filter_true_of_mem (by intro p hp; rwa [mem_singleton.mp hp]),card_singleton]
  rw [hd',one,none,card_empty,h.triple D hd] at eq
  omega

theorem block_count (hd : D ∈ H) :
    H.card = (restrict H (V \ D)).card + 1 + ∑ x ∈ D, (row H (V \ D) x).card := by
  have eq := h.complement_count D
  have none : unused H D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (mem_filter.mp hp).2 _ hd (mem_powersetCard.mp (mem_filter.mp hp).1).1
  have one := h.only_block hd
  have sum := sum_congr (s₁ := D) (s₂ := D) rfl (fun x hx => h.block_row_count hd hx)
  rw [sum_add_distrib,← card_eq_sum_ones,h.triple D hd] at sum
  rw [none,card_empty,one,card_singleton,h.triple D hd,show Nat.choose 3 2 = 3 by decide] at eq
  omega

theorem add_block (hd : D ∈ H) (sep : Disjoint B D) :
    (restrict H (B ∪ D)).card = (restrict H B).card + 1 + ∑ x ∈ D, (row H B x).card := by
  have he := (h.restrictTo (B ∪ D)).block_count (mem_restrict.mpr ⟨hd,subset_union_right⟩)
  have eq : (B ∪ D) \ D = B := by
    have := disjoint_left.mp sep
    ext; simp; grind
  have er (x : ℕ) (hx : x ∈ D) : row (restrict H (B ∪ D)) B x = row H B x := by
    ext p
    simp only [mem_row,mem_restrict]
    exact ⟨fun e => ⟨e.1,e.2.1,e.2.2.1⟩,fun e => ⟨e.1,e.2.1,e.2.2,
      insert_subset (mem_union_right _ hx) (e.1.trans subset_union_left)⟩⟩
  rw [eq,restrict_again H subset_union_left] at he
  rw [he]
  exact congrArg _ (sum_congr rfl (fun x hx => congrArg card (er x hx)))

end System

end A401266Lean
