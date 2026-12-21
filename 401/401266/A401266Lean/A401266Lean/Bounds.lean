import A401266Lean.Directions

/-! Transfer bounds between orders. The lower and upper envelopes describe
the arithmetic used after the individual bounds have been established. -/

namespace A401266Lean
open Finset

theorem upper_transfer (n m : ℕ) : f n ≤ f m + (n-m) := by
  induction n with
  | zero => simpa using f_mono (Nat.zero_le m)
  | succ n ih =>
    by_cases h : n < m
    · exact (f_mono (Nat.succ_le_of_lt h)).trans (Nat.le_add_right _ _)
    · have := f_step n
      omega

theorem lower_transfer {m b : ℕ} (hb : b ≤ f m) (n : ℕ) :
    b - (m-n) ≤ f n := by
  have := upper_transfer m n
  omega

theorem bounds_at {L U : Finset (ℕ × ℕ)} (n : ℕ) (hu : U.Nonempty)
    (hlow : ∀ p ∈ L, p.2 ≤ f p.1) (hup : ∀ p ∈ U, f p.1 ≤ p.2) :
    L.sup (fun p => p.2 - (p.1-n)) ≤ f n ∧
    f n ≤ U.inf' hu (fun p => p.2 + (n-p.1)) := by
  constructor
  · exact Finset.sup_le fun p hp => lower_transfer (hlow p hp) n
  · exact Finset.le_inf'_iff.mpr fun p hp =>
      (upper_transfer n p.1).trans (Nat.add_le_add_right (hup p hp) _)

theorem through_nine :
    (List.range 9).map (fun i => f (i+1)) = [1,2,2,3,4,4,4,4,4] := by
  change [f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9] = _
  rw [f_small (n:=1) (by decide),f_small (n:=2) (by decide),f_three,f_four,f_five,
    Affine.five_to_nine (n:=6) (by decide) (by decide),
    Affine.five_to_nine (n:=7) (by decide) (by decide),
    Affine.five_to_nine (n:=8) (by decide) (by decide),
    Affine.five_to_nine (n:=9) (by decide) (by decide)]

theorem through_twenty_seven {n : ℕ} (hn : n ≤ 27) : f n ≤ 9 :=
  (f_mono hn).trans Affine.twenty_seven_upper

end A401266Lean
