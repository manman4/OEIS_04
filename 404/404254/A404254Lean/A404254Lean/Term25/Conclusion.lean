import A404254Lean.Term25.Outputs

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

/-- Twelve external inputs. In particular the two template modes share
one catalogue, and no assumption mentions the values at 22, 23 or 24.
The finite outputs include their semantic coverage contracts. -/
structure Outputs (c : Catalogues) : Prop where
  upper : UpperCounts
  five : ∃ (T : Graph) (X : Vertices), NoFiveRows T X ∧
    ∀ (G : Graph) (D : Vertices), D.card = 13 → G.free D 5 → G.alphaLE D 2 → Entry G D (T,X)
  masks : ∃ S R norm, CatalogOutput c S R norm
  sixteen : ∃ C, Steps Family C 16 ∧ ∀ (G : Graph) (s : Vertices), s.card = 16 → ¬C G s
  low : OutsideTests
  seven : SevenOutput c
  six : SixOutput c
  census : OutsideCensus
  table : PatternOutput
  direct : DirectOutput
  avoid : AvoidOutput
  last : LastOutput

theorem Outputs.toChecks {c : Catalogues} (o : Outputs c) : FiniteChecks := by
  obtain ⟨S,R,norm,raw⟩ := o.masks
  have catalog := raw.complete
  obtain ⟨C,steps,empty⟩ := o.sixteen
  refine ⟨o.upper,?_,fun _ _ => all_masks catalog,empty_level steps empty,o.low,
    fun G H D h => o.seven G H D (high_leaf catalog h),
    fun G H A J h => o.six G H A J (high_leaf catalog h),o.census,
    table_of_output o.table,direct_output o.direct,avoid_output o.avoid,last_output o.last⟩
  intro G D n f a
  obtain ⟨T,X,test,rep⟩ := o.five
  obtain ⟨g,r,e⟩ := rep G D n f a
  change D.image g = X at e
  exact pull_no_five r (by rw [e]; exact test)

theorem term25_of_outputs {c : Catalogues} (o : Outputs c) : F 25 = 8 :=
  term25_of_checks o.toChecks

end A404254Lean.Term25
