import A404152Lean.Generators
import A404152Lean.Stages

/-! Normalize in the original integer coordinates. Every retained generator
stays primitive, including those tested before selecting a clause. -/
namespace A404152Lean.Cone
open Finset

noncomputable def gcdPolicy : Policy := fun ι _ f =>
  let g := fun x => divisor (fun i => (f i x).num)
  { run := fun x => if 0 < g x then ((g x : ℚ)⁻¹ • x) else x
    spec := by
      intro x
      split
      · rename_i h
        exact ⟨_,inv_pos.mpr (show (0:ℚ) < g x by exact_mod_cast h),rfl⟩
      · exact ⟨1,one_pos,(one_smul ℚ x).symm⟩ }

variable {ι : Type} [Fintype ι] {f : ι → Row ι} {x y : Point ι}
  {R S : Rays ι} {u : ι → ℤ}

theorem gcdPolicy_reads (r : Reads f x u) (p : 0 < divisor u) :
    (gcdPolicy ι f).run x = (divisor u : ℚ)⁻¹ • x := by
  have e : (fun i => (f i x).num) = u := by funext i; simp [r i]
  change (if 0 < divisor (fun i => (f i x).num) then
    ((divisor (fun i => (f i x).num) : ℚ)⁻¹ • x) else x) = _
  rw [e,if_pos p]

theorem gcdPolicy_fixes (h : Generator f x) : (gcdPolicy ι f).run x = x := by
  obtain ⟨v,r,_,c⟩ := h
  have p := divisor_pos c.nonzero
  have e := c (divisor v) p ((divisor_spec _ _).mp (dvd_refl _))
  rw [gcdPolicy_reads r p,e,Int.cast_one,inv_one,one_smul]

theorem gcdPolicy_cross (gx : Generator f x) (gy : Generator f y)
    (a b : Finset ι) (p : 0 < equation f a b x) (q : equation f a b y < 0) :
    Generator f ((gcdPolicy ι f).run (cross (equation f a b) x y)) := by
  obtain ⟨u,r,nu,cu⟩ := gx
  obtain ⟨v,s,nv,_⟩ := gy
  have d := equation_integral r a b
  have e := equation_integral s a b
  rw [d] at p
  rw [e] at q
  obtain ⟨pos,c,n,t,_⟩ := cross_primitive r s d e (by exact_mod_cast p)
    (by exact_mod_cast q) nu nv cu.nonzero
  rw [gcdPolicy_reads (cross_entries r s d e) pos]
  exact ⟨_,t,n,c⟩

theorem child_generators (old : ∀ x ∈ R, Generator f x) (a b : Finset ι) :
    ∀ y ∈ child (gcdPolicy ι f) R (equation f a b), Generator f y := by
  rintro _ ⟨x,⟨h,_⟩,rfl⟩
  rcases h with ⟨i,_⟩ | ⟨v,i,w,j,p,q,rfl⟩
  · rw [gcdPolicy_fixes (old x i)]; exact old x i
  · exact gcdPolicy_cross (old v i) (old w j) a b p q

theorem visit_generators {cs : Groups ι}
    (rowsEq : ∀ c ∈ cs, ∀ L ∈ c, ∃ a b, equation f a b = L)
    {d : ℕ} {F : FilterRule ι} (old : ∀ x ∈ R, Generator f x)
    (out : S ∈ visit (gcdPolicy ι f) F cs d R) : ∀ x ∈ S, Generator f x := by
  induction d generalizing R with
  | zero => exact (show False from out).elim
  | succ d ih =>
    rw [visit,Set.mem_setOf_eq] at out
    obtain ⟨_,j⟩ := out
    cases e : select R cs none with
    | none =>
      rw [e] at j
      change S = R at j
      exact j.symm ▸ old
    | some u =>
      rw [e] at j
      obtain ⟨L,h,_,out'⟩ := j
      obtain ⟨c,i,_,rfl⟩ := (select_some _ _ _ _ e).resolve_left (by simp)
      obtain ⟨a,b,rfl⟩ := rowsEq c i L (mem_options.mp h).1
      exact ih (child_generators old a b) out'

theorem ordered_generators [DecidableEq ι] {input : Layer ι}
    (old : ∀ R ∈ input, ∀ x ∈ R, Generator f x)
    (pos : ι → ℕ) (first : Bool) (mask : Finset ι) (s : Finset (Finset ι))
    (F : FilterRule ι) :
    ∀ R ∈ run (gcdPolicy ι f) F (ordered pos first f mask s) input,
      ∀ x ∈ R, Generator f x := by
  rintro S ⟨R,i,j⟩
  exact visit_generators (fun _ u _ v => ordered_equation pos first f mask s u v) (old R i) j

theorem single_generators {n : ℕ} (F : FilterRule (Fin n)) (mask : Finset (Fin n))
    (k : ℕ) : ∀ R ∈ single (gcdPolicy _ cumulative) F mask k,
      ∀ x ∈ R, Generator cumulative x := by
  unfold single
  apply ordered_generators
  rintro R (rfl : R = initial _) _ ⟨i,rfl⟩
  exact initial_generator i

def Stage.PrimitiveOutput (D : Stage) : Prop :=
  ∀ R ∈ D.output, ∀ x ∈ R, Generator D.read x

theorem more_generators {D : Stage} (old : D.PrimitiveOutput) (o : Bool) :
    (more gcdPolicy o D).PrimitiveOutput := by
  unfold Stage.PrimitiveOutput
  apply ordered_generators
  rintro _ ⟨R,i,rfl⟩
  exact lift_generators (old R i) D.anchor D.last

theorem series_generators (n : ℕ) (o : Bool) (t : ℕ) :
    (series gcdPolicy n o t).PrimitiveOutput := by
  induction t with
  | zero => exact single_generators _ _ _
  | succ t ih => exact more_generators ih o

end A404152Lean.Cone
