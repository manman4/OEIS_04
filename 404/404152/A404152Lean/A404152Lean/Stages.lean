import A404152Lean.Append

/-! Concrete layer inputs. The first group is increasing. Each new
entry of the other parity is the new minimum of the second group. -/
namespace A404152Lean.Cone
open Finset

abbrev Policy := (ι : Type) → Normalizer ι

structure Stage where
  I : Type
  [idx : Fintype I]
  [dec : DecidableEq I]
  read : I → Row I
  ones : ReadsOnes read
  anchor : Option I
  last : ∀ i, anchor = some i → ∀ x, read i x = x i
  odd : I → Prop
  output : Layer I
  valid : ∀ R ∈ output, Valid R
  finite : output.Finite

attribute [instance] Stage.idx Stage.dec

def Stage.layout (D : Stage) : Layout where
  Index := D.I
  Coord := D.I
  read := D.read
  output := D.output
  finite := D.finite

variable {ι : Type} [Fintype ι]

noncomputable def maskOf (odd : ι → Prop) : Finset ι := by
  classical
  exact univ.filter odd

theorem maskOf_pattern {odd : ι → Prop} {v : ι → ℤ} (p : Pattern odd v) :
    Compatible (maskOf odd) v := by
  exact .inr fun i => by simpa [maskOf] using p i

noncomputable def filterFor (f : ι → Row ι) (odd : ι → Prop) : FilterRule ι := by
  classical
  exact if h : ∃ i, odd i then parityRule f odd h else unrestricted _

theorem filterFor_allowed {odd : ι → Prop} {v : ι → ℤ} {f : ι → Row ι} {x : Point ι}
    (r : Reads f x v) (p : Pattern odd v) : (filterFor f odd).allowed x := by
  unfold filterFor
  split
  · exact ⟨v,r,p⟩
  · trivial

def startSize (o : Bool) : ℕ := if o then 6 else 5

noncomputable def start (N : Policy) (n : ℕ) (o : Bool) : Stage where
  I := Fin n
  read := cumulative
  ones := cumulative_ones
  anchor := none
  last := by simp
  odd := fun _ => o = true
  output := single (N (Fin n)) (filterFor cumulative (fun _ => o = true))
    (maskOf (fun _ => o = true)) (startSize o)
  valid := by
    intro R i
    exact run_valid (by rintro S (rfl : S = initial _); exact initial_valid) i
  finite := run_finite _ _ _ (Set.finite_singleton _)

/-- Only six-sets containing the new entry are generated. When the
first group consists of evens, five evens already force a violation. -/
noncomputable def added (ι : Type) [Fintype ι] [DecidableEq ι] (o : Bool)
    (mask : Finset (Option ι)) : Finset (Finset (Option ι)) :=
  (univ.powersetCard 6).filter fun S => none ∈ S ∧ (o = true ∨ (S ∩ mask).card ≠ 1)

noncomputable def more (N : Policy) (o : Bool) (D : Stage) : Stage where
  I := Option D.I
  read := extendRead D.anchor D.read
  ones := extend_ones D.ones D.last
  anchor := some none
  last := by
    intro i e
    obtain rfl := Option.some.inj e
    exact fun _ => rfl
  odd := prepend (o = false) D.odd
  output :=
    let f := extendRead D.anchor D.read
    let odd := prepend (o = false) D.odd
    let m := maskOf odd
    run (N _) (filterFor f odd) (encode f m (added D.I o m)) (expand D.anchor D.output)
  valid := by
    intro R i
    apply run_valid _ i
    rintro _ ⟨S,j,rfl⟩
    exact lift_valid (D.valid S j) _
  finite := run_finite _ _ _ (D.finite.image _)

noncomputable def series (N : Policy) (n : ℕ) (o : Bool) : ℕ → Stage
  | 0 => start N n o
  | k+1 => more N o (series N n o k)

end A404152Lean.Cone
