import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational cones. The coordinates are consecutive differences, so that
the ordering inequalities become coordinatewise nonnegativity. -/
namespace A404152Lean.Cone

abbrev Point (ι : Type) := ι → ℚ
abbrev Rays (ι : Type) := Set (Point ι)
abbrev Row (ι : Type) := Point ι →ₗ[ℚ] ℚ

variable {ι : Type} {R S : Rays ι} {x y : Point ι}

/-- Finite nonnegative rational combinations, including the empty sum. -/
inductive Hull (R : Rays ι) : Point ι → Prop
  | zero : Hull R 0
  | ray {x} : x ∈ R → Hull R x
  | add {x y} : Hull R x → Hull R y → Hull R (x+y)
  | mul {a : ℚ} {x} : 0 ≤ a → Hull R x → Hull R (a • x)

theorem Hull.bind (h : Hull R x) (f : ∀ y ∈ R, Hull S y) : Hull S x := by
  induction h with
  | zero => exact .zero
  | ray i => exact f _ i
  | add _ _ a b => exact a.add b
  | mul t _ a => exact .mul t a

theorem Hull.map {κ : Type} {T : Rays κ} (h : Hull R x)
    (f : Point ι →ₗ[ℚ] Point κ) (ok : ∀ y ∈ R, Hull T (f y)) : Hull T (f x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | ray i => exact ok _ i
  | add _ _ a b => rw [map_add]; exact a.add b
  | mul t _ a => rw [map_smul]; exact .mul t a

theorem Hull.vanish (h : Hull R x) {L : Row ι} (v : ∀ r ∈ R, L r = 0) : L x = 0 := by
  induction h with
  | zero => exact map_zero _
  | ray i => exact v _ i
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | mul _ _ a => rw [map_smul,a,smul_zero]

theorem Hull.weak (h : Hull R x) {L : Row ι} (v : ∀ r ∈ R, 0 ≤ L r) : 0 ≤ L x := by
  induction h with
  | zero => simp
  | ray i => exact v _ i
  | add _ _ a b => rw [map_add]; exact add_nonneg a b
  | mul t _ a => rw [map_smul]; exact mul_nonneg t a

def NN (x : Point ι) : Prop := ∀ i, 0 ≤ x i
def Interior (x : Point ι) : Prop := ∀ i, 0 < x i

theorem Hull.nn (h : Hull R x) (v : ∀ r ∈ R, NN r) : NN x := by
  induction h with
  | zero => exact fun _ => le_rfl
  | ray i => exact v _ i
  | add _ _ a b => exact fun i => add_nonneg (a i) (b i)
  | mul t _ a => exact fun i => mul_nonneg t (a i)

/-- The closure under feasible subtraction follows from the homogeneous
equations, and will be preserved by every exact cut. -/
structure Regular (R : Rays ι) : Prop where
  nonneg : ∀ r ∈ R, NN r
  subtract : ∀ {x y}, Hull R x → Hull R y → NN (x-y) → Hull R (x-y)

theorem regular_of_rows (F : Set (Row ι))
    (e : ∀ z, Hull R z ↔ NN z ∧ ∀ L ∈ F, L z = 0) : Regular R := by
  refine ⟨fun _ i => ((e _).mp (.ray i)).1,?_⟩
  intro a b ha hb h
  apply (e _).mpr
  refine ⟨h,fun L i => ?_⟩
  rw [map_sub,((e _).mp ha).2 L i,((e _).mp hb).2 L i,sub_zero]

theorem regular_transfer (r : Regular R) (eq : ∀ z, Hull S z ↔ Hull R z) :
    Regular S := by
  refine ⟨fun _ i => ((eq _).mp (.ray i)).nn r.nonneg,?_⟩
  intro a b ha hb u
  exact (eq _).mpr (r.subtract ((eq _).mp ha) ((eq _).mp hb) u)

/-- Replacing rays by positive multiples, even with repeated representatives,
does not change the hull. -/
def Rescaled (R S : Rays ι) : Prop :=
  (∀ r ∈ R, ∃ s ∈ S, ∃ a : ℚ, 0 < a ∧ r = a • s) ∧
  (∀ s ∈ S, ∃ r ∈ R, ∃ a : ℚ, 0 < a ∧ s = a • r)

theorem rescaled_hull (e : Rescaled R S) (z : Point ι) : Hull R z ↔ Hull S z := by
  constructor
  · intro h
    apply h.bind
    intro u i
    obtain ⟨v,j,a,p,rfl⟩ := e.1 u i
    exact .mul p.le (.ray j)
  · intro h
    apply h.bind
    intro u i
    obtain ⟨v,j,a,p,rfl⟩ := e.2 u i
    exact .mul p.le (.ray j)

theorem one_ray {r : Point ι} : Hull {r} x ↔ ∃ a : ℚ, 0 ≤ a ∧ x = a • r := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,le_rfl,(zero_smul _ _).symm⟩
    | ray i => exact ⟨1,zero_le_one,by rw [one_smul]; exact i⟩
    | add _ _ a b =>
      obtain ⟨u,p,rfl⟩ := a
      obtain ⟨v,q,rfl⟩ := b
      exact ⟨_,add_nonneg p q,(add_smul _ _ _).symm⟩
    | mul t _ a =>
      obtain ⟨u,p,rfl⟩ := a
      exact ⟨_,mul_nonneg t p,(mul_smul _ _ _).symm⟩
  · rintro ⟨a,h,rfl⟩
    exact .mul h (.ray rfl)

end A404152Lean.Cone
