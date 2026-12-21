import A401266Lean.SeventeenReduction
import A401266Lean.ThreeSplits

/-! The tests read filtered views of a common generation. In particular, a fifteen-point base with seventeen blocks is not tested at that level but remains eligible as a predecessor. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Layers
open RowSearch
variable {b : Policy}

def CycleTest (b : Policy) : Prop :=
  ∀ T B, Built b T B → T.card = 15 → (B.card = 15 ∨ B.card = 16) →
    ∀ S G r l, ¬ CycleData T B S G r l

def SplitTest (b : Policy) : Prop :=
  ∀ T B, Built b T B → T.card = 15 → B.card = 16 →
    ∀ W D r l, ¬ SplitData T B W D r l

theorem test_three (c : CycleTest b) : TestThree := by
  intro T B sys ht ha S G r l data
  have size : B.card = 15 ∨ B.card = 16 := data.shape.imp And.left And.left
  have bound : B.card ≤ cap T.card := by rw [ht]; change B.card ≤ 17; omega
  exact c T B (generate b sys ha (by omega) (by omega) bound) ht size S G r l data

theorem test_four (s : SplitTest b) : TestFour := by
  intro T B sys ht ha size
  have bound : B.card ≤ cap T.card := by rw [ht,size]; decide
  exact s T B (generate b sys ha (by omega) (by omega) bound) ht size

theorem shared_tests :
    SmallTest b → LargeTest b → CycleTest b → SplitTest b →
      TestOne ∧ TestTwo ∧ TestThree ∧ TestFour :=
  fun s l c t => ⟨test_one s,test_two l,test_three c,test_four t⟩

theorem shared_splits (sm : SmallTest b) (lg : LargeTest b)
    (cy : CycleTest b) (sp : SplitTest b)
    (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8) :
    ∃ a b c d X Y, SplitBounds V H a b c d X Y := by
  obtain ⟨one,two,three,four⟩ := shared_tests sm lg cy sp
  exact h.reduce_to_splits hv ha one two three four

end Layers

end A401266Lean
