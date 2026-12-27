import A404152Lean.Small
import A404152Lean.Upper

/-! Small exact values and the concrete finite tests for the remaining upper bounds. -/

namespace A404152Lean
open Finset

def p11 : Finset ℤ := {1,2,3,4,5}
def p19 : Finset ℤ := {1,2,3,4,5,6,7,8,10}
def p29 : Finset ℤ := {1,2,3,4,5,6,7,8,9,10,12,15,16,18}
def p43 : Finset ℤ := {1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,24,27,28,30}

private theorem four_cut {S : Finset ℤ} (c : S.card = 4)
    {T L : Finset ℤ} (sub : T ⊆ S) (size : T.card = 3) (ls : L ⊆ T)
    (eq : T.sum (signAt L) = 0) : OddCut S :=
  ⟨T,mem_powerset.mpr sub,fun h => by rw [h,c] at size; omega,
   by rw [size],L,mem_powerset.mpr ls,eq⟩

theorem test_eleven : UpperTest p11 4 := by
  intro S i _
  left
  obtain ⟨s,c⟩ := mem_powersetCard.mp i
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (s := S) (t := p11) (by rw [c]; decide)
  have eq : S = p11.erase x := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨s,nx⟩) (by rw [card_erase_of_mem hx,c]; decide)
  rw [eq] at c ⊢
  simp [p11] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact four_cut c (T := {2,3,5}) (L := {5}) (by decide) (by decide) (by decide) (by decide)
  · exact four_cut c (T := {1,3,4}) (L := {4}) (by decide) (by decide) (by decide) (by decide)
  · exact four_cut c (T := {1,4,5}) (L := {5}) (by decide) (by decide) (by decide) (by decide)
  · exact four_cut c (T := {1,2,3}) (L := {3}) (by decide) (by decide) (by decide) (by decide)
  · exact four_cut c (T := {1,2,3}) (L := {3}) (by decide) (by decide) (by decide) (by decide)

theorem h_eleven : h 11 ≤ 3 := by
  have u := upper_sound (by simp [Positive,p11]) (by decide) test_eleven
  rw [show p11.card = 5 by decide] at u
  exact Nat.le_of_lt_succ u

theorem initial_segment {n : ℕ} (a : 1 ≤ n) (b : n ≤ 11) :
    h n = if n ≤ 2 then 1 else if n ≤ 5 then 2 else 3 := by
  split
  · exact le_antisymm ((h_mono ‹n ≤ 2›).trans h_two) (h_one.trans (h_mono a))
  split
  · exact le_antisymm ((h_mono ‹n ≤ 5›).trans h_five) (h_three.trans (h_mono (by omega)))
  · exact le_antisymm ((h_mono b).trans h_eleven) (h_six.trans (h_mono (by omega)))

theorem eleven_terms : [h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11] =
    [1,1,2,2,2,3,3,3,3,3,3] := by
  simp (disch := decide) [initial_segment]

structure UpperChecks : Prop where
  at19 : UpperTest p19 5
  at29 : UpperTest p29 6
  at43 : UpperTest p43 7

theorem remaining_upper (checks : UpperChecks) :
    h 19 ≤ 4 ∧ h 29 ≤ 5 ∧ h 43 ≤ 6 := by
  have u := upper_sound (by simp [Positive,p19]) (by decide) checks.at19
  have v := upper_sound (by simp [Positive,p29]) (by decide) checks.at29
  have w := upper_sound (by simp [Positive,p43]) (by decide) checks.at43
  rw [show p19.card = 9 by decide] at u
  rw [show p29.card = 14 by decide] at v
  rw [show p43.card = 21 by decide] at w
  exact ⟨Nat.le_of_lt_succ u,Nat.le_of_lt_succ v,Nat.le_of_lt_succ w⟩

end A404152Lean
