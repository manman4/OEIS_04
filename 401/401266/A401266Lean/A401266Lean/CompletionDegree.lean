import A401266Lean.SevenOutside

/-! The number of pairs completed outside equals the internal degree minus three, with a unit correction only at the middle of a three-vertex path. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def centre (V T : Points) (H : Family) (x : ℕ) : Prop :=
  (T ∩ missingPartners V H x).card = 2

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16)
include h hv hc hs ht hq hb

theorem completion_degree (hx : x ∈ T) :
    let d := degree (restrict H T) x
    let p := (row H (V \ T) x).card
    (p + 3 = d ∧ ¬ centre V T H x) ∨
    (p + 2 = d ∧ centre V T H x ∧ (unused H T).card = 2 ∧ (unused H (V \ T)).card = 0 ∧
      ∀ y ∈ T, centre V T H y → x = y) := by
  dsimp only
  obtain ⟨A,B,ca,cb,dis,eq,l,r,e⟩ := h.square_leave hv hc
  obtain ⟨_,_,alt⟩ := h.split_sizes hv hc hs ht hq hb ca cb dis eq l r e
  have sub : T.erase x \ neighbors H V x = T ∩ missingPartners V H x := by
    ext; simp [missingPartners]; grind
  have bal := h.row_balance hs hx
  rw [ht,sub] at bal
  have uniq (a : ℕ) (ha : a ∈ T) (c : centre V T H a) :
      (a ∈ T ∩ A ∧ (T ∩ B).card = 2) ∨ (a ∈ T ∩ B ∧ (T ∩ A).card = 2) := by
    unfold centre at c
    by_cases aa : a ∈ A
    · rw [l a aa] at c
      exact Or.inl ⟨mem_inter.mpr ⟨ha,aa⟩,c⟩
    by_cases ab : a ∈ B
    · rw [r a ab] at c
      exact Or.inr ⟨mem_inter.mpr ⟨ha,ab⟩,c⟩
    have hf : a ∈ fullPoints V H := by
      by_contra hn
      have hm : a ∈ A ∪ B := eq.symm ▸ (show a ∈ deficient23 V H from mem_sdiff.mpr ⟨hs ha,hn⟩)
      exact ab ((mem_union.mp hm).resolve_left aa)
    simp [e a hf] at c
  by_cases low : x ∈ deficient23 V H
  · rw [(h.low_degree hv hc low).1] at bal
    have ux : (T ∩ missingPartners V H x).card = 1 ∨ centre V T H x := by
      unfold centre
      rw [← eq] at low
      rcases mem_union.mp low with xa|xb
      · rw [l x xa]; omega
      · rw [r x xb]; omega
    rcases ux with one|two
    · exact Or.inl ⟨by omega,by unfold centre; omega⟩
    have u := uniq x hx two
    refine Or.inr ⟨by unfold centre at two; omega,two,by omega,by omega,?_⟩
    intro y hy cy
    rcases u with ⟨xa,bc⟩|⟨xb,ac⟩ <;> rcases uniq y hy cy with ⟨ya,bc'⟩|⟨yb,ac'⟩
    · exact card_le_one.mp (show (T ∩ A).card ≤ 1 by omega) x xa y ya
    · omega
    · omega
    · exact card_le_one.mp (show (T ∩ B).card ≤ 1 by omega) x xb y yb
  · have hf : x ∈ fullPoints V H := by by_contra hn; exact low (mem_sdiff.mpr ⟨hs hx,hn⟩)
    rw [e _ hf,inter_empty,card_empty,(mem_filter.mp hf).2] at bal
    exact Or.inl ⟨by omega,by simp [centre,e _ hf]⟩

end System

end A401266Lean
