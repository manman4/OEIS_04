import A403114Lean.Propagation

namespace A403114

/-- The published values, as the target of the finite proof, not as hypotheses
about any particular graph or about the sequence itself. -/
def reportedValues : Fin 28 → ℕ := ![
  1,1,2,2,3,3,3,3,4,4,4,4,5,5,5,6,6,6,6,6,7,7,7,7,8,8,8,8]

/-- All lower witnesses and propagation steps are connected to the original
sequence definition. Exactly three finite upper bounds remain as premises. -/
theorem first_twenty_eight_of_finite_upper_bounds
    (h8 : a 8 ≤ 3) (h12 : a 12 ≤ 4) (h20 : a 20 ≤ 6) :
    ∀ i : Fin 28, a (i.val+1)=reportedValues i := by
  have h58 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 8) : a n=3 :=
    Nat.le_antisymm ((a_mono hu).trans h8)
      (lower_bound_propagates hl (by rw [a_five]))
  have h912 (n : ℕ) (hl : 9 ≤ n) (hu : n ≤ 12) : a n=4 :=
    Nat.le_antisymm ((a_mono hu).trans h12)
      (lower_bound_propagates hl four_le_a_nine)
  have h15 : a 15 ≤ 5 := by
    have hh := a_le_remove_three (n := 15) (by decide)
    norm_num at hh
    omega
  have h1315 (n : ℕ) (hl : 13 ≤ n) (hu : n ≤ 15) : a n=5 :=
    Nat.le_antisymm ((a_mono hu).trans h15)
      (lower_bound_propagates hl five_le_a_thirteen)
  have h1620 (n : ℕ) (hl : 16 ≤ n) (hu : n ≤ 20) : a n=6 :=
    Nat.le_antisymm ((a_mono hu).trans h20)
      (lower_bound_propagates hl six_le_a_sixteen)
  have h24 : a 24 ≤ 7 := (upper_21_to_24_of_twenty h20).2.2.2
  have h2124 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 24) : a n=7 :=
    Nat.le_antisymm ((a_mono hu).trans h24)
      (lower_bound_propagates hl seven_le_a_twenty_one)
  have h28 : a 28 ≤ 8 := (upper_25_to_28_of_twenty_four h24).2.2.2
  have h2528 (n : ℕ) (hl : 25 ≤ n) (hu : n ≤ 28) : a n=8 :=
    Nat.le_antisymm ((a_mono hu).trans h28)
      (lower_bound_propagates hl eight_le_a_twenty_five)
  intro i
  fin_cases i <;> norm_num [reportedValues,a_one,a_two,a_three,a_four,a_five,a_six,a_seven]
  all_goals first
    | exact h58 _ (by decide) (by decide)
    | exact h912 _ (by decide) (by decide)
    | exact h1315 _ (by decide) (by decide)
    | exact h1620 _ (by decide) (by decide)
    | exact h2124 _ (by decide) (by decide)
    | exact h2528 _ (by decide) (by decide)

end A403114
