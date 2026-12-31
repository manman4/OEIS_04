import A404254Lean.Term25.PoolRun

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

/-- A node first trims its pool, then recurses into an inclusive suffix.
The cut may depend on all previously selected rows via the remainder R. -/
abbrev CutAt := Vertices → ℕ → Prop

inductive BranchRun (key : ℕ → ℕ) (ok : ℕ → ℕ → Prop) (trim : CutAt)
    (node : Vertices → Prop) (step : Vertices → ℕ → Prop) :
    Vertices → Vertices → List ℕ → Prop
  | done (P) : node ∅ → BranchRun key ok trim node step P ∅ []
  | take {i : ℕ} {P R : Vertices} {xs : List ℕ} : i ∈ R → node R → step R i →
      key i ∈ P.filter (trim R) →
      BranchRun key ok trim node step
        ((P.filter (trim R)).filter fun j => key i ≤ j ∧ ok (key i) j)
        (R.erase i) xs →
      BranchRun key ok trim node step P R (i :: xs)

theorem Walk.survives {S R P : Vertices} {key : ℕ → ℕ} {k : ℕ} {xs : List ℕ}
    {step : Vertices → ℕ → Prop} {node : Vertices → Prop} {trim : CutAt}
    {ok : ℕ → ℕ → Prop} (w : Walk key step k R xs) (p : R ⊆ S)
    (test : ∀ Q ⊆ S, node Q)
    (cut : ∀ Q ⊆ S, node Q → ∀ i ∈ Q, trim Q (key i))
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ok (key i) (key j))
    (init : ∀ i ∈ R, key i ∈ P) : BranchRun key ok trim node step P R xs := by
  induction w generalizing P with
  | done => exact .done _ (test _ p)
  | @take i l r xs m _ pass tail ih =>
    have live : ∀ j ∈ r, key j ∈ P.filter (trim r) :=
      fun j h => mem_filter.mpr ⟨init j h,cut r p (test r p) j h⟩
    refine .take m (test _ p) pass (live i m) (ih (Subset.trans (erase_subset ..) p) ?_)
    intro j h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨live j t,tail.order.2.2.2.1 j
      (List.mem_toFinset.mp (by rw [tail.order.2.1]; exact h)),pair i (p m) j (p t) ne.symm⟩

end A404254Lean.Term25
