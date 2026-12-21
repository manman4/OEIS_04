import A401266Lean.CoreLabels

/-! An independent nine-set in the enlarged system uses one or two of the added points. Since they form a block with the third point, no pair of them can carry a label in the base. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

def CoreCover (H : Family) (B D : Points) : Prop :=
  ∀ J ⊆ D, J.card = 1 ∨ J.card = 2 →
    ∀ I ∈ targets B (restrict H B) (9 - J.card), rowHit (row H B) J I

namespace System
variable (h : System V H)
include h

theorem core_cover_iff (hd : D ∈ H) (sep : Disjoint B D)
    (hb : alpha B (restrict H B) ≤ 8) :
    alpha (B ∪ D) (restrict H (B ∪ D)) ≤ 8 ↔ CoreCover H B D := by
  constructor
  · intro le J sj size I hi
    obtain ⟨si,fi,ci⟩ := mem_targets.mp hi
    have sub : J ∪ I ⊆ B ∪ D := union_subset (sj.trans subset_union_right) (si.trans subset_union_left)
    have bad : ¬ Free H (J ∪ I) := by
      intro free
      have ub := (le_alpha sub ((free_restrict sub).mpr free)).trans le
      rw [card_union_of_disjoint (sep.symm.mono sj si)] at ub
      omega
    rcases (h.mixed_iff (h.small_free (by omega : J.card ≤ 2)) ((free_restrict si).mp fi)).mp bad with hit|hit
    · obtain ⟨x,hx,p,hp,sp⟩ := hit
      exact ⟨x,hx,p,mem_row.mpr ⟨sp.trans si,(mem_row.mp hp).2⟩,sp⟩
    · obtain ⟨z,hz,p,hp,sp⟩ := hit
      have e := linear_iff_unique_pair.mp h.linear p (mem_row.mp hp).2.1 _ (mem_row.mp hp).2.2
        D hd (subset_insert _ _) (sp.trans sj)
      exact (disjoint_left.mp sep (si hz) (e ▸ mem_insert_self z p)).elim
  intro covers
  by_contra! hn
  obtain ⟨S,ss,fs,cs⟩ := (le_alpha_iff (h.restrictTo (B ∪ D))).mp (show 9 ≤ _ by omega)
  have free := (free_restrict ss).mp fs
  have sj : S \ B ⊆ D := fun _ hz =>
    (mem_union.mp (ss (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
  have lt := card_lt_card (show S \ B ⊂ D from
    ⟨sj,fun ds => free D hd (ds.trans sdiff_subset)⟩)
  rw [h.triple _ hd] at lt
  have si : S ∩ B ⊆ B := inter_subset_right
  have fi := (free_restrict si).mpr (free.subset inter_subset_left)
  have sz := (le_alpha si fi).trans hb
  have sum := card_sdiff_add_card_inter S B
  obtain ⟨x,hx,p,hp,sp⟩ := covers _ sj (by omega) _
    (mem_targets.mpr ⟨si,fi,by omega⟩)
  exact free _ (mem_row.mp hp).2.2 (insert_subset (mem_sdiff.mp hx).1 (sp.trans inter_subset_left))

end System

end A401266Lean
