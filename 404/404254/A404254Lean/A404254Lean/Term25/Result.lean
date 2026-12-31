import A404254Lean.Term25.Patterns
import A404254Lean.Term25.LastTest

/-! Conditional result for order 25 only. The inputs below are specifications
of the finite checks. This module does not certify runs of external code. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

structure FiniteChecks : Prop where
  upper : UpperCounts
  five : ∀ G : Graph, ∀ D : Vertices, D.card = 13 → G.free D 5 → G.alphaLE D 2 → NoFiveRows G D
  masks : ∀ G : Graph, ∀ H : Vertices, H.card = 14 → Inside G H → SeesTwo G H → NoMask G H
  sixteen : EmptySixteen
  low : OutsideTests
  seven : NoHighSeven
  six : NoHighSix
  census : OutsideCensus
  table : InsideTable
  direct : DirectEmpty
  avoid : AvoidEmpty
  last : LastEmpty

theorem lower_of_checks (h : FiniteChecks) : 8 ≤ F 25 := by
  apply lower_iff.mpr
  intro G s n b
  have a := b.two_of_no_rows n (fun D _ => h.five G D)
  have cap : Cap G s 14 := fun _ m =>
    b.maximum a m (fun H _ => h.masks G H)
  have bound := cap_thirteen b a n cap h.seven h.six h.census h.table
  exact no_small_maximum b a n bound h.sixteen h.low h.direct h.avoid h.last

theorem term25_of_checks (h : FiniteChecks) : F 25 = 8 :=
  le_antisymm (upper_of_counts h.upper).2.2 (lower_of_checks h)

end A404254Lean.Term25
