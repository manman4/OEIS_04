import A401266Lean.TenOptions

/-! Explicit data for the four seven-block representatives with a point of degree one. Each route is recorded by its vertices and undirected edges. Exhaustion of the list is a separate computational input. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}

def points : Points := {0,1,2,3,4,5,6,7,8,9}
def D₀ : Points := {0,1,2}

def Route (Y : Points) (G : Family) (D R : Points) (E : Family) (k : ℕ) : Prop :=
  D ∈ G ∧ (∑ x ∈ D, degree G x) = k ∧
  (∀ x ∈ R, x ∈ Y \ D ∧ degree G x = 2 ∧ degree (restrict G (Y \ D)) x = 2) ∧
  ∀ p ∈ E, p ⊆ R ∧ p.card = 2 ∧ ∃ t ∈ restrict G (Y \ D), p ⊆ t

def listed (G : Family) (R : Points) (E : Family) (m : ℕ) : Prop :=
  G.card = 7 ∧ degree G 0 = 1 ∧ degree G 1 = m ∧ degree G 2 = 2 ∧
    Route points G D₀ R E (3 + m)

def first : Family := {D₀,{3,5,7},{4,6,8},{2,7,8},{3,4,9},{6,7,9},{5,8,9}}
def second : Family := {D₀,{3,4,5},{5,6,8},{4,7,8},{2,6,9},{1,7,9},{3,8,9}}
def third : Family := {D₀,{4,5,7},{3,6,8},{3,5,9},{4,6,9},{1,7,9},{2,8,9}}
def fourth : Family := {D₀,{5,6,7},{3,5,8},{4,6,8},{3,4,9},{2,7,9},{1,8,9}}

theorem path : listed first {4,3,5} {{4,3},{3,5}} 1 := by
  unfold listed Route
  decide +kernel

theorem triangle : listed second {3,4,5} {{3,4},{4,5},{5,3}} 2 := by
  unfold listed Route
  decide +kernel

theorem square₁ : listed third {3,5,4,6} {{3,5},{5,4},{4,6},{6,3}} 2 := by
  unfold listed Route
  decide +kernel

theorem square₂ : listed fourth {3,5,6,4} {{3,5},{5,6},{6,4},{4,3}} 2 := by
  unfold listed Route
  decide +kernel

end SevenRoutes

end A401266Lean
