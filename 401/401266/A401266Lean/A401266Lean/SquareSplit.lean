import A401266Lean.SquareCount

/-! The two sides can meet the fifteen points in sizes (1,1), (1,2) or (2,1). The last two cases differ only by orientation. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem System.split_sizes (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16) {A B : Points}
    (ca : A.card = 2) (cb : B.card = 2) (dis : Disjoint A B) (eq : A ∪ B = deficient23 V H)
    (left : ∀ x ∈ A, missingPartners V H x = B)
    (right : ∀ x ∈ B, missingPartners V H x = A)
    (empty : ∀ x ∈ fullPoints V H, missingPartners V H x = ∅) :
    let S := V \ T
    let a := (T ∩ A).card
    let b := (T ∩ B).card
    (restrict H T).card = 16 ∧ (restrict H S).card = 8 ∧
    ((a = 1 ∧ b = 1 ∧ (unused H T).card = 1 ∧ (unused H S).card = 1) ∨
      (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ (unused H T).card = 2 ∧ (unused H S).card = 0)) := by
  dsimp only
  have side (D : Points) (hd : D ⊆ A ∪ B) (cd : D.card = 2) :
      ((V \ T) ∩ D).card + (T ∩ D).card = 2 := by
    have sub : D ⊆ V := hd.trans (eq.symm ▸ (show deficient23 V H ⊆ V from sdiff_subset))
    have se : (V \ T) ∩ D = D \ (T ∩ D) := by ext; simp; grind
    rw [se,card_sdiff_of_subset inter_subset_right]
    have := card_le_card (show T ∩ D ⊆ D from inter_subset_right)
    omega
  have ea := side A subset_union_left ca
  have eb := side B subset_union_right cb
  have sq := h.square_count hs dis eq left right empty
  have sq' := h.square_count (show V \ T ⊆ V from sdiff_subset) dis eq left right empty
  have size : ((V \ T) ∩ deficient23 V H).card =
      ((V \ T) ∩ A).card + ((V \ T) ∩ B).card := by
    rw [← eq,inter_union_distrib_left,card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right)]
  have pos : 0 < ((V \ T) ∩ deficient23 V H).card := by
    apply card_pos.mpr
    obtain ⟨z,hz,hn⟩ := not_subset.mp hq
    exact ⟨z,mem_inter.mpr ⟨mem_sdiff.mpr ⟨sdiff_subset hz,hn⟩,hz⟩⟩
  obtain ⟨he,ec,_,cap,_⟩ := h.fifteen_balance hv hc hs ht
  have total := sum_le_sum cap
  rw [sum_const,card_sdiff_of_subset hs,hv,ht] at total
  change _ ≤ 56 at total
  have ab : 0 < (T ∩ A).card * (T ∩ B).card := by omega
  have pa := Nat.pos_of_mul_pos_right ab
  have pb := Nat.pos_of_mul_pos_left ab
  rcases (show (T ∩ A).card = 1 ∨ (T ∩ A).card = 2 by omega) with c|c <;>
    rcases (show (T ∩ B).card = 1 ∨ (T ∩ B).card = 2 by omega) with d|d <;>
    rw [c,d] at sq <;>
    rw [show ((V \ T) ∩ A).card = 2 - (T ∩ A).card by omega,
      show ((V \ T) ∩ B).card = 2 - (T ∩ B).card by omega,c,d] at sq' <;> omega

end A401266Lean
