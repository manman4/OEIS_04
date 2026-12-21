import A401266Lean.TwinOrder

/-! Split an independent target into internal points and roots. For size eight both roots occur. For seven, there are five internal points and two roots or six internal points and one root. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem anchor_target_local (ne : a ≠ b) (away : Disjoint C ({a,b} : Points))
    (inside : ∀ t ∈ H, t ⊆ C) (hx : alpha C H ≤ 6)
    {k : ℕ} (hk : k = 7 ∨ k = 8) :
    T ∈ targets (base a b C) H k ↔
    ∃ U W : Points, T = U ∪ W ∧ U ⊆ C ∧ Free H U ∧ W ⊆ {a,b} ∧
      ((U.card = k - 2 ∧ W = {a,b}) ∨ (k = 7 ∧ U.card = 6 ∧ W.card = 1)) := by
  have sr : ({a,b} : Points).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  rw [mem_targets]
  constructor
  · rintro ⟨sub,free,sz⟩
    have sw : T \ C ⊆ ({a,b} : Points) := by
      intro x hm
      have hs := sub (sdiff_subset hm)
      simp only [base,mem_insert,mem_singleton] at hs ⊢
      exact hs.imp_right (fun h' => h'.resolve_right (mem_sdiff.mp hm).2)
    have sf := free.subset (inter_subset_left (s₁ := T) (s₂ := C))
    have cap := (le_alpha inter_subset_right sf).trans hx
    have lim := card_le_card sw
    have sum := card_sdiff_add_card_inter T C
    refine ⟨T ∩ C,T \ C,?_,inter_subset_right,sf,sw,?_⟩
    · ext; simp; tauto
    · by_cases full : (T \ C).card = 2
      · exact .inl ⟨by omega,eq_of_subset_of_card_le sw (by omega)⟩
      · right; omega
  · rintro ⟨U,W,rfl,su,fu,sw,sizes⟩
    refine ⟨union_subset (fun _ m => mem_insert_of_mem (mem_insert_of_mem (su m)))
      (sw.trans (by intro x e; simp [base] at e ⊢; tauto)),?_,?_⟩
    · intro p hp sp
      apply fu p hp
      intro x m
      exact (mem_union.mp (sp m)).resolve_right fun e =>
        disjoint_left.mp away (inside _ hp m) (sw e)
    · rw [card_union_of_disjoint (away.mono su sw)]
      rcases sizes with ⟨eq,rfl⟩|other <;> omega

namespace Oriented
variable (o : Oriented V H a b c d A C)
include o

theorem anchor_target (h : System V H) (hx : alpha C (restrict H C) = 6)
    {k : ℕ} (hk : k = 7 ∨ k = 8) :
    T ∈ targets (base a b C) (restrict H (base a b C)) k ↔
    ∃ U W : Points, T = U ∪ W ∧ U ⊆ C ∧ Free (restrict H C) U ∧ W ⊆ {a,b} ∧
      ((U.card = k - 2 ∧ W = {a,b}) ∨ (k = 7 ∧ U.card = 6 ∧ W.card = 1)) := by
  rw [o.base_blocks h]
  exact anchor_target_local o.frame.ne (disjoint_left.mpr fun _ hm => o.flip.root_away hm)
    (fun _ hp => (mem_restrict.mp hp).2) hx.le hk

theorem anchor_hit {e : Points} {l r : ℕ} (se : e ⊆ C) (hl : l ∈ C) (hr : r ∈ C)
    (su : U ⊆ C) (sw : W ⊆ ({a,b} : Points)) :
    (∃ p ∈ tripleRow a b e l r, p ⊆ U ∪ W) ↔
      e ⊆ U ∨ (a ∈ W ∧ l ∈ U) ∨ (b ∈ W ∧ r ∈ U) := by
  have off (x : ℕ) (hx : x ∈ C) : x ∉ W := fun m => o.flip.root_away hx (sw m)
  have na : a ∉ U := fun m => o.flip.root_away (su m) (by simp)
  have nb : b ∉ U := fun m => o.flip.root_away (su m) (by simp)
  have ei : e ⊆ U ∪ W ↔ e ⊆ U := ⟨fun h _ m => (mem_union.mp (h m)).resolve_right
    (off _ (se m)),fun h => h.trans subset_union_left⟩
  simp [tripleRow,ei,insert_subset_iff,na,nb,off l hl,off r hr]

end Oriented

end A401266Lean
