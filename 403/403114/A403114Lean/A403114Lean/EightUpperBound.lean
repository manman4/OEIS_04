import A403114Lean.EightFiniteProof
import A403114Lean.ReportedValues

namespace A403114

/-- The finite Boolean theorem applies to every simple graph on eight vertices. -/
theorem a_eight_le : a 8 ≤ 3 := by
  classical
  apply a_le_iff.mpr
  intro G
  have hc := eightCoverSearch_sound (encodeGraph8 G)
    (eightCoverSearch_true (encodeGraph8 G))
  apply cochromaticNumber_le_of_colorable
  exact colorable_pullback (fun v : Fin 8 => v) Function.injective_id
    (fun v w => (graph8_encode_adj G v w).symm) hc

theorem a_eight : a 8 = 3 := by
  have hl := lower_bound_propagates (by decide : 7 ≤ 8) (by rw [a_seven] : 3 ≤ a 7)
  exact Nat.le_antisymm a_eight_le hl

theorem a_eleven : a 11 = 4 := by
  have hu := a_le_remove_three (n := 11) (by decide)
  norm_num [a_eight] at hu
  exact Nat.le_antisymm hu
    (lower_bound_propagates (by decide : 9 ≤ 11) four_le_a_nine)

/-- The first eleven published values now follow without finite upper premises. -/
theorem first_eleven : ∀ i : Fin 11,
    a (i.val+1)=reportedValues (i.castLE (by decide)) := by
  intro i
  fin_cases i <;>
    norm_num [reportedValues,a_one,a_two,a_three,a_four,a_five,a_six,a_seven,
      a_eight,a_nine,a_ten,a_eleven]
  all_goals decide +kernel

/-- The order-eight premise has been discharged. Only the finite upper bounds
at orders twelve and twenty remain visible as hypotheses. -/
theorem first_twenty_eight_of_upper_twelve_and_twenty
    (h12 : a 12 ≤ 4) (h20 : a 20 ≤ 6) :
    ∀ i : Fin 28, a (i.val+1)=reportedValues i :=
  first_twenty_eight_of_finite_upper_bounds a_eight_le h12 h20

end A403114
