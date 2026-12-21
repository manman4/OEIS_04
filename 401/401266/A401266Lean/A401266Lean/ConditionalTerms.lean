import A401266Lean.ThroughTwentyTwo
import A401266Lean.TwentySix

/-! Only orders 23 through 25 use the hypothesis ruling out a counterexample at order 23. This file does not discharge that hypothesis. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def NoCounterexample23 : Prop :=
  ∀ V H, System V H → V.card = 23 → alpha V H ≤ 8 → False

theorem nine_le_f_iff : 9 ≤ f 23 ↔ NoCounterexample23 := by
  rw [le_f_iff]
  constructor
  · intro lo V H h hv bad
    have := lo V H h hv
    omega
  · intro ex V H h hv
    by_contra! bad
    exact ex V H h hv (by omega)

theorem twenty_three_to_twenty_five (ex : NoCounterexample23) {n : ℕ}
    (hl : 23 ≤ n) (hu : n ≤ 25) : f n = 9 :=
  le_antisymm (through_twenty_seven (by omega)) ((nine_le_f_iff.mpr ex).trans (f_mono hl))

theorem terms_of_no_counterexample (ex : NoCounterexample23) :
    (List.range 27).map (fun i => f (i+1)) =
      [1,2,2,3,4,4,4,4,4,5,6,6,6,6,6,7,7,7,7,8,8,8,9,9,9,9,9] := by
  change (List.range 22).map (fun i => f (i+1)) ++ [f 23,f 24,f 25,f 26,f 27] = _
  rw [through_twenty_two,
    twenty_three_to_twenty_five ex (n := 23) (by decide) (by decide),
    twenty_three_to_twenty_five ex (n := 24) (by decide) (by decide),
    twenty_three_to_twenty_five ex (n := 25) (by decide) (by decide),
    twenty_six_and_twenty_seven.1,twenty_six_and_twenty_seven.2]
  rfl

end A401266Lean
