import A403114Lean.Ramsey
import A403114Lean.CycleFive
import A403114Lean.CycleProduct
import A403114Lean.PartialProduct
import A403114Lean.PaleyWitnesses

namespace A403114

theorem a_le_remove_three {n : ℕ} (hn : 6 ≤ n) : a n ≤ a (n-3)+1 :=
  a_le_of_homogeneous_size (exists_homogeneous_three hn)

theorem a_le_remove_four {n : ℕ} (hn : 20 ≤ n) : a n ≤ a (n-4)+1 :=
  a_le_of_homogeneous_size (exists_homogeneous_four hn)

theorem a_seven : a 7 = 3 := by
  have hu := a_le_remove_three (n := 7) (by decide)
  norm_num [a_four] at hu
  have hl := a_mono (by decide : 6 ≤ 7)
  rw [a_six] at hl
  omega

theorem a_nine : a 9 = 4 := by
  have hu := a_le_remove_three (n := 9) (by decide)
  norm_num [a_six] at hu
  exact Nat.le_antisymm hu four_le_a_nine

theorem a_ten : a 10 = 4 := by
  have hu := a_le_remove_three (n := 10) (by decide)
  norm_num [a_seven] at hu
  have hl := lower_bound_propagates (by decide : 9 ≤ 10) four_le_a_nine
  exact Nat.le_antisymm hu hl

/-- Once the finite order-20 upper bound is supplied, propagation to order 24
is a theorem. The order-20 premise is deliberately visible. -/
theorem upper_21_to_24_of_twenty (h20 : a 20 ≤ 6) :
    a 21 ≤ 7 ∧ a 22 ≤ 7 ∧ a 23 ≤ 7 ∧ a 24 ≤ 7 := by
  have h21 := a_succ_le 20
  have h22 := a_add_two_le 20
  have h23 := a_le_remove_three (n := 23) (by decide)
  have h24 := a_le_remove_four (n := 24) (by decide)
  norm_num at h21 h22 h23 h24
  omega

/-- Upper-bound propagation beyond order 24, with its finite premise exposed. -/
theorem upper_25_to_28_of_twenty_four (h24 : a 24 ≤ 7) :
    a 25 ≤ 8 ∧ a 26 ≤ 8 ∧ a 27 ≤ 8 ∧ a 28 ≤ 8 := by
  have h25 := a_succ_le 24
  have h26 := a_add_two_le 24
  have h27 := a_le_remove_three (n := 27) (by decide)
  have h28 := a_le_remove_four (n := 28) (by decide)
  norm_num at h25 h26 h27 h28
  omega

/-- The explicit order-25 witness and the order-20 upper bound imply the final
four reported values. The unresolved finite premise remains explicit. -/
theorem a_25_to_28_of_upper_twenty (h20 : a 20 ≤ 6) :
    a 25 = 8 ∧ a 26 = 8 ∧ a 27 = 8 ∧ a 28 = 8 := by
  have h24 := (upper_21_to_24_of_twenty h20).2.2.2
  obtain ⟨h25,h26,h27,h28⟩ := upper_25_to_28_of_twenty_four h24
  have l25 := eight_le_a_twenty_five
  have l26 := lower_bound_propagates (by decide : 25 ≤ 26) l25
  have l27 := lower_bound_propagates (by decide : 25 ≤ 27) l25
  have l28 := lower_bound_propagates (by decide : 25 ≤ 28) l25
  exact ⟨Nat.le_antisymm h25 l25,Nat.le_antisymm h26 l26,
    Nat.le_antisymm h27 l27,Nat.le_antisymm h28 l28⟩

/-- The new order-21 witness supplies the lower bounds missing from the
propagation through order 24. The order-20 upper premise remains explicit. -/
theorem a_21_to_24_of_upper_twenty (h20 : a 20 ≤ 6) :
    a 21 = 7 ∧ a 22 = 7 ∧ a 23 = 7 ∧ a 24 = 7 := by
  obtain ⟨h21,h22,h23,h24⟩ := upper_21_to_24_of_twenty h20
  have l21 := seven_le_a_twenty_one
  have l22 := lower_bound_propagates (by decide : 21 ≤ 22) l21
  have l23 := lower_bound_propagates (by decide : 21 ≤ 23) l21
  have l24 := lower_bound_propagates (by decide : 21 ≤ 24) l21
  exact ⟨Nat.le_antisymm h21 l21,Nat.le_antisymm h22 l22,
    Nat.le_antisymm h23 l23,Nat.le_antisymm h24 l24⟩

end A403114
