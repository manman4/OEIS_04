import A401266Lean.ShapeReduction
import A401266Lean.TwinEnumeration
import A401266Lean.SharedTests

/-! Test five needs two groups of three rows, not an independence test on the ambient system. The ambient family supplies notation for the projected rows. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace FinalSplit
open SevenRoutes RowSearch
variable {X Y D P Q R : Points} {E G : Family} {a b c d z k : ℕ} {e : ℕ → ℕ}


def Side (V : Points) (H : Family) :=
  SideLayers.Built V H ∧ SideLayers.Local V H ∧ alpha V H = 6

theorem both (s : SplitBounds V H a b c d X Y) (h : System V H) :
    Side X (restrict H X) ∧ Side Y (restrict H Y) := by
  have gen := s.generate_both h (Equiv.refl _) (Equiv.refl _)
  simp [rename] at gen
  exact ⟨⟨gen.1.1,gen.1.2,s.alphaX⟩,⟨gen.2.1,gen.2.2,s.alphaY⟩⟩

def FiveRows (H : Family) (T X P Q : Points) (z : ℕ) :=
  let G := restrict H T
  let r := row H T
  (r z).card = 8 ∧
  (∀ i ∈ P ∪ Q, (r i).card = 7 ∧ (omitted H T i).card = 2) ∧
  (∀ i ∈ insert z (P ∪ Q), Feasible (unused G T) (targets T G 8) (r i) ∧
    ∀ u ∈ omitted H T i, u ∈ X ∧ 4 ≤ degree G u) ∧
  (∀ i ∈ P ∪ Q, CompatibleRows H T z i) ∧
  (∀ A ∈ ({P,Q} : Family), ∀ i ∈ A, ∀ j ∈ A, i ≠ j → CompatibleRows H T i j) ∧
  (∀ i ∈ P, ∀ j ∈ Q, Disjoint (r i) (r j))

def TestFive : Prop :=
  ∀ V H a b c d X Y D z P Q, System V H → V.card = 23 → H.card = 83 →
    Sides V H a b c d X Y → Side X (restrict H X) → (restrict H X).card = 12 →
    Side Y (restrict H Y) → (restrict H Y).card = 6 → TwinGroups Y (restrict H Y) D z P Q →
    CoreCover H (base a b X) D →
    let T := coreSet a b X D
    T.card = 16 → (restrict H T).card = 22 →
    (∀ i ∈ T, degree (restrict H T) i ≤ 5) → ¬ FiveRows H T X P Q z

theorem five (check : TestFive) (s : SplitBounds V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (floor15 : Min15 V H) (cx : (restrict H X).card = 12) (cy : (restrict H Y).card = 6) :
    False := by
  obtain ⟨D,z,P,Q,g⟩ := (h.restrictTo Y).twin_groups s.cy s.alphaY.le cy
  have u := s.toSides
  have o : Oriented V H a b c d Y X := Or.inr u
  obtain ⟨sx,sy⟩ := both s h
  obtain ⟨size,count⟩ := g.core_size u h hv hc cx
  obtain ⟨cz,rest⟩ := g.outer_sizes u h hv hc cx
  refine check _ _ _ _ _ _ _ _ _ _ _ _ h hv hc u sx cx sy cy g
    (u.route_cover h g.iso.1 s.alphaX ha).1 size count
    (fun _ hi => g.core_upper u h hv hc cx floor15 hi)
    ⟨cz,rest,?_,g.compatibility u h ha⟩
  intro i hi
  rw [g.union,insert_erase g.center] at hi
  exact ⟨h.link_feasible ha (g.core_sub u) (by rw [o.outside]; exact hi),
    fun _ hu => g.leaves u h hv hc cx hi hu⟩

end FinalSplit

end A401266Lean
