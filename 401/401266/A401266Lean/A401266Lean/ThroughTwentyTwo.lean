import A401266Lean.TwentyDegrees
import A401266Lean.Nineteen
import A401266Lean.TwentyTwo

/-! The order-twenty lower bound and the order-twenty-two construction meet. -/

namespace A401266Lean

theorem twenty_to_twenty_two {n : ℕ} (hl : 20 ≤ n) (hu : n ≤ 22) : f n = 8 :=
  le_antisymm ((f_mono hu).trans FourLetters.twenty_two_upper) (eight_le_f_twenty.trans (f_mono hl))

theorem through_twenty_two :
    (List.range 22).map (fun i => f (i+1)) =
      [1,2,2,3,4,4,4,4,4,5,6,6,6,6,6,7,7,7,7,8,8,8] := by
  change (List.range 19).map (fun i => f (i+1)) ++ [f 20,f 21,f 22] = _
  rw [through_nineteen,twenty_to_twenty_two (n:=20) (by decide) (by decide),
    twenty_to_twenty_two (n:=21) (by decide) (by decide),
    twenty_to_twenty_two (n:=22) (by decide) (by decide)]
  rfl

end A401266Lean
