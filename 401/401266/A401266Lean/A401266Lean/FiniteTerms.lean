import A401266Lean.SplitSeven
import A401266Lean.ConditionalTerms

/-! Conditional reduction for orders one through twenty-seven. The fields of FiniteInputs are external mathematical results, not claims that Lean has run or verified any enumerator. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace FinalSplit
open SevenRoutes RowSearch
variable {X Y D P Q R : Points} {E G : Family} {a b c d z k : ℕ} {e : ℕ → ℕ}


structure FiniteInputs (b : Policy) : Prop where
  small : Layers.SmallTest b
  large : Layers.LargeTest b
  cycle : Layers.CycleTest b
  split : Layers.SplitTest b
  ten : TenClass
  seven : SevenClasses
  regular : LastShapes.AtMostTwo
  fifth : TestFive
  sixth : TestSix
  seventh : TestSeven
  eighth : LastShapes.TestEight

variable {b₀ : Policy}

theorem FiniteInputs.eliminate (input : FiniteInputs b₀) (s : SplitBounds V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (floor15 : Min15 V H) : False := by
  rcases s.counts with ⟨cx,cy⟩|⟨cx,cy⟩|⟨cx,cy⟩
  · exact five input.fifth s h hv hc ha floor15 cx cy
  · exact six input.ten input.sixth s h hv hc ha (h.min14 hv floor15) cx cy
  · exact seven_or_eight input.seven input.regular input.seventh input.eighth
      s h hv hc ha floor15 cx cy

theorem FiniteInputs.exclude (input : FiniteInputs b₀) : NoCounterexample23 := by
  intro V H h hv ha
  obtain ⟨one,two,three,four⟩ := Layers.shared_tests input.small input.large input.cycle input.split
  obtain ⟨a,b,c,d,X,Y,s⟩ := h.reduce_to_splits hv ha one two three four
  have hc := (h.reduce_to_square hv ha one two).1
  exact input.eliminate s h hv hc ha (h.min15 hv ha one two three four)

theorem FiniteInputs.lower (input : FiniteInputs b₀) : 9 ≤ f 23 :=
  nine_le_f_iff.mpr input.exclude

theorem FiniteInputs.terms (input : FiniteInputs b₀) :
    (List.range 27).map (fun i => f (i+1)) =
      [1,2,2,3,4,4,4,4,4,5,6,6,6,6,6,7,7,7,7,8,8,8,9,9,9,9,9] :=
  terms_of_no_counterexample input.exclude

end FinalSplit

end A401266Lean
