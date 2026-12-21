import A401266Lean.SixteenBound
import A401266Lean.ElevenBound
import A401266Lean.Cyclic

/-! Lower bound in order sixteen and the first nineteen values. -/
namespace A401266Lean

theorem seven_le_f_sixteen : 7 ≤ f 16 := by
  apply le_f_iff.mpr
  intro V H hs hv
  by_contra! hn
  have bad : BadSixteen V H := ⟨hs,hv,by omega⟩
  obtain ⟨S,D,B,h⟩ := bad.model
  exact h.impossible

theorem sixteen_to_nineteen {n : ℕ} (hl : 16 ≤ n) (hu : n ≤ 19) : f n = 7 :=
  le_antisymm ((f_mono hu).trans Cyclic.nineteen_upper) (seven_le_f_sixteen.trans (f_mono hl))

theorem through_nineteen :
    (List.range 19).map (fun i => f (i+1)) =
      [1,2,2,3,4,4,4,4,4,5,6,6,6,6,6,7,7,7,7] := by
  change (List.range 15).map (fun i => f (i+1)) ++ [f 16,f 17,f 18,f 19] = _
  rw [through_fifteen,sixteen_to_nineteen (n:=16) (by decide) (by decide),
    sixteen_to_nineteen (n:=17) (by decide) (by decide),
    sixteen_to_nineteen (n:=18) (by decide) (by decide),
    sixteen_to_nineteen (n:=19) (by decide) (by decide)]
  rfl

end A401266Lean
