import A401266Lean.RouteEdgeCount

/-! The two remaining regular degree patterns on ten points. In each model D is the first block and E is the set of extra points used before point 9. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

def star : Family := {{0,1,2},{0,3,4},{1,5,7},{2,6,8},{5,6,9},{3,7,9},{4,8,9}}
def tri : Family := {{3,4,5},{0,1,6},{1,2,7},{0,2,8},{3,6,9},{5,7,9},{4,8,9}}
def sd : Points := {0,3,4}
def se : Points := {5,6}
def td : Points := {3,4,5}
def te : Points := {0,1,2}

def checked (G : Family) : Prop :=
  G.card = 7 ∧ (∀ t ∈ G, t ⊆ points ∧ t.card = 3) ∧
  (∀ t ∈ G, ∀ u ∈ G, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ i ∈ points, degree G i = if i = 9 then 3 else 2)

theorem models : checked star ∧ checked tri := by
  unfold checked
  decide +kernel

theorem systems (c : checked G) : System points G :=
  ⟨fun _ m => (c.2.1 _ m).1,fun _ m => (c.2.1 _ m).2,c.2.2.1⟩

def gaps (Y : Points) (G : Family) (w : ℕ) :=
  (Y.erase w).filter fun i => ∀ t ∈ G, ¬ ({w,i} : Points) ⊆ t

theorem gap_test :
    gaps points star 9 = {0,1,2} ∧ gaps points tri 9 = {0,1,2} ∧
    gaps points star 9 ∈ star ∧ gaps points tri 9 ∉ tri := by decide +kernel

theorem free_six :
    (∃ s ∈ points.powersetCard 6, restrict star s = ∅) ∧
    (∃ s ∈ points.powersetCard 6, restrict tri s = ∅) := by
  decide +kernel

end LastShapes

end A401266Lean
