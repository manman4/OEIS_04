import A404152Lean.Endpoints
import A404152Lean.Reach

/-! Assembly of the interval bounds. These are implications with open
mathematical premises. In particular, coverage by terminal rays is not
an external numerical test. -/
namespace A404152Lean

/-- The search must still establish this coverage for the three parity splits. -/
def RayCoverage : Prop :=
  ∀ S, Candidate S → ∃ (P : Finset ℤ) (m : ℤ), 0 < m ∧ scale m P = S ∧ Rejected P

theorem lower_thirty_of_rays (ten : PositiveBound 10 5) (nine : OddBound)
    (cover : RayCoverage) : 6 ≤ h 30 := by
  refine lower_thirty ten nine ?_
  intro A r S s c
  obtain ⟨P,m,hm,e,t⟩ := cover S c
  exact rejected_excludes r hm (by rwa [e]) t

theorem interval_eq {l n r k : ℕ} (lo : k ≤ h l) (hi : h r ≤ k)
    (a : l ≤ n) (b : n ≤ r) : h n = k :=
  le_antisymm ((h_mono b).trans hi) (lo.trans (h_mono a))

def value (n : ℕ) : ℕ :=
  if n ≤ 2 then 1 else if n ≤ 5 then 2 else if n ≤ 11 then 3 else
  if n ≤ 19 then 4 else if n ≤ 29 then 5 else 6

theorem on_interval (six : PositiveBound 6 4) (ten : PositiveBound 10 5)
    (nine : OddBound) (cover : RayCoverage) (upper : UpperChecks)
    {n : ℕ} (a : 1 ≤ n) (b : n ≤ 43) : h n = value n := by
  obtain ⟨i,j,k⟩ := remaining_upper upper
  unfold value
  split
  · exact interval_eq h_one h_two a (by omega)
  split
  · exact interval_eq h_three h_five (by omega) (by omega)
  split
  · exact interval_eq h_six h_eleven (by omega) (by omega)
  split
  · exact interval_eq (lower_twelve six) i (by omega) (by omega)
  split
  · exact interval_eq (lower_twenty ten) j (by omega) (by omega)
  · exact interval_eq (lower_thirty_of_rays ten nine cover) k (by omega) b

/-- Conditional on the positive-set bounds, terminal coverage and upper tests. -/
theorem terms_of_reductions (six : PositiveBound 6 4) (ten : PositiveBound 10 5)
    (nine : OddBound) (cover : RayCoverage) (upper : UpperChecks) :
    [h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,
     h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,h 20,h 21,h 22,
     h 23,h 24,h 25,h 26,h 27,h 28,h 29,h 30,h 31,h 32,h 33,
     h 34,h 35,h 36,h 37,h 38,h 39,h 40,h 41,h 42,h 43] =
    [1,1,2,2,2,3,3,3,3,3,3,
     4,4,4,4,4,4,4,4,5,5,5,
     5,5,5,5,5,5,5,6,6,6,6,
     6,6,6,6,6,6,6,6,6,6] := by
  simp (disch := decide) only [on_interval six ten nine cover upper]
  rfl

end A404152Lean
