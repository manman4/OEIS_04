import A404254Lean.Term25.Ordered

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

/-- Separate candidate lists for each position. A constant list and an
inclusive suffix implement selection with repetition. -/
abbrev Pools := ℕ → Vertices
abbrev Guard := ℕ → ℕ → ℕ → ℕ → Prop

noncomputable def advance (pool : Pools) (ok : Guard) (i a : ℕ) : Pools :=
  fun j => (pool j).filter fun b => a ≤ b ∧ ok i a j b

inductive PoolRun (key : ℕ → ℕ) (ok : Guard) (accept : Vertices → ℕ → Prop) :
    Pools → Vertices → List ℕ → Prop
  | done (P : Pools) : PoolRun key ok accept P ∅ []
  | take {i : ℕ} {R : Vertices} {xs : List ℕ} {P : Pools} : i ∈ R → key i ∈ P i → accept R i →
      PoolRun key ok accept (advance P ok i (key i)) (R.erase i) xs →
      PoolRun key ok accept P R (i :: xs)

theorem Walk.retain {key : ℕ → ℕ} {ok : Guard} {acc : Vertices → ℕ → Prop}
    {k : ℕ} {R : Vertices} {xs : List ℕ} (walk : Walk key acc k R xs)
    {P : Pools} (init : ∀ i ∈ R, key i ∈ P i)
    (pairs : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ok i (key i) j (key j)) :
    PoolRun key ok acc P R xs := by
  induction walk generalizing P with
  | done => exact .done _
  | @take i l s xs m _ test tail ih =>
    refine .take m (init i m) test (ih ?_ ?_)
    · intro j h
      obtain ⟨ne,p⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨init j p,tail.order.2.2.2.1 j
        (List.mem_toFinset.mp (by rw [tail.order.2.1]; exact h)),pairs i m j p ne.symm⟩
    exact fun _ a _ b => pairs _ (mem_erase.mp a).2 _ (mem_erase.mp b).2

theorem advance_removed {P : Pools} {ok : Guard} {i a j b : ℕ}
    (h : b ∈ advance P ok i a j) : b ∈ P j ∧ a ≤ b ∧ ok i a j b :=
  mem_filter.mp h

end A404254Lean.Term25
