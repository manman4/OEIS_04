import A401266Lean.SelectionWeight

/-! Double counting block incidences, including the equality case of the averaging bound. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S : Points} {M : Family} {k : ℕ}

theorem selections_sum (W U : Points) (M H : Family) :
    ∑ S ∈ selections W U M ∅, (restrict H S).card =
      ∑ t ∈ H, (selections W U M t).card := by
  have eq (t : Points) : selections W U M t =
      (selections W U M ∅).filter (fun S => t ⊆ S) := by
    ext S
    simp [mem_selections]
  conv_rhs =>
    arg 2
    ext t
    rw [eq t]
  unfold restrict
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

private theorem sum_times (A : Family) (f : Points → ℕ) (n : ℕ) :
    (∑ x ∈ A, f x * n) = (∑ x ∈ A, f x) * n := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih => rw [sum_insert ha,sum_insert ha,ih,Nat.add_mul]

theorem Layout.average (g : Layout W U M) (h : System W H)
    (low : ∀ S, Picks W U M S → k ≤ (restrict H S).card) :
    k * 8 ≤ ∑ t ∈ H, 2 ^ (t ∩ U).card ∧
    ((∑ t ∈ H, 2 ^ (t ∩ U).card) = k * 8 → ∀ S, Picks W U M S → (restrict H S).card = k) := by
  let L := selections W U M ∅
  have pos : 0 < L.card := card_pos.mpr g.has_selection
  have lo (S : Points) (hs : S ∈ L) := low S (mem_selections.mp hs).1
  have le := sum_le_sum lo
  rw [sum_const_nat (m:=k) (fun _ _ => rfl)] at le
  have up := sum_le_sum (s:=H) (fun t ht => g.triple_weight (h.inside t ht) (h.triple t ht))
  rw [sum_times H (fun t => (selections W U M t).card) 8,← selections_sum] at up
  conv_rhs at up =>
    arg 2
    ext t
    rw [Nat.mul_comm]
  rw [sum_times H (fun t => 2 ^ (t ∩ U).card),Nat.mul_comm _ (selections W U M ∅).card] at up
  have prod := (Nat.mul_le_mul_right 8 le).trans up
  rw [Nat.mul_assoc] at prod
  refine ⟨Nat.le_of_mul_le_mul_left prod pos,?_⟩
  intro eq S s
  rw [eq,← Nat.mul_assoc] at up
  have upper := Nat.le_of_mul_le_mul_right up (by decide : 0 < 8)
  have hs : S ∈ L := mem_selections.mpr ⟨s,empty_subset _⟩
  apply le_antisymm _ (low S s)
  by_contra! gt
  have lt := sum_lt_sum lo ⟨S,hs,gt⟩
  rw [sum_const_nat (m:=k) (fun _ _ => rfl)] at lt
  exact (not_lt_of_ge upper) lt

theorem System.weight_identity (h : System V H) (U : Points) :
    (∑ t ∈ H, 2 ^ (t ∩ U).card) + (unused H U).card =
    H.card + (∑ z ∈ U, degree H z) + U.card.choose 2 + (restrict H U).card := by
  have term (t : Points) (ht : t ∈ H) :
      2 ^ (t ∩ U).card = 1 + (t ∩ U).card + (t ∩ U).card.choose 2 +
        (if t ⊆ U then 1 else 0) := by
    have tc := h.triple t ht
    have le : (t ∩ U).card ≤ 3 := (card_le_card inter_subset_left).trans tc.le
    have iff3 : t ⊆ U ↔ (t ∩ U).card = 3 := by
      constructor
      · intro hs
        rw [inter_eq_left.mpr hs,tc]
      · intro he
        exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    simp only [iff3]
    have cases : (t ∩ U).card = 0 ∨ (t ∩ U).card = 1 ∨ (t ∩ U).card = 2 ∨
        (t ∩ U).card = 3 := by omega
    rcases cases with e|e|e|e <;> rw [e] <;> decide
  have total := sum_congr (s₁:=H) rfl term
  simp only [sum_add_distrib,← sum_filter,← card_eq_sum_ones] at total
  have := h.used_on U
  rw [degree_sum_on]
  unfold restrict
  omega

end A401266Lean
