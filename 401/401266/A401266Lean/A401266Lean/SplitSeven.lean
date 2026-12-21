import A401266Lean.SplitSix
import A401266Lean.RouteNormalize

/-! The seven-block classification distinguishes the four named representatives from the final degree profile. Transporting a named route gives the path, triangle or four-cycle required by the seventh test. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace FinalSplit
open SevenRoutes RowSearch
variable {X Y D P Q R : Points} {E G : Family} {a b c d z k : ℕ} {e : ℕ → ℕ}


def SevenClasses : Prop :=
  ∀ Y G, Side Y G → Y.card = 10 → G.card = 7 →
    Iso points first Y G ∨ Iso points second Y G ∨ Iso points third Y G ∨
    Iso points fourth Y G ∨ LastShapes.Regular Y G

def Named (Y : Points) (G : Family) :=
  ∃ D R E k, Route Y G D R E k ∧ ∀ rank : ℕ → ℕ, Set.InjOn rank R → Pattern R E k rank

theorem named {m i j l : ℕ} {F : Family} (iso : Iso points F Y G)
    (t : listed F R E m) (ready : Ready R E (3 + m) i j l) : Named Y G := by
  obtain ⟨p,rfl,rfl⟩ := iso
  exact ⟨_,_,_,_,t.2.2.2.2.transport p.injective,ready.detect p.injective⟩

theorem classify_seven (cls : SevenClasses) (sy : Side Y G) (sz : Y.card = 10)
    (cg : G.card = 7) : Named Y G ∨ LastShapes.Regular Y G := by
  rcases cls Y G sy sz cg with one|two|three|four|last
  · exact .inl (named one path ready_cases.1)
  · exact .inl (named two triangle ready_cases.2.1)
  · exact .inl (named three square₁ ready_cases.2.2.1)
  · exact .inl (named four square₂ ready_cases.2.2.2)
  · exact .inr last

def TestSeven : Prop :=
  ∀ V H a b c d X Y D R E k, System V H → V.card = 23 → H.card = 83 →
    Sides V H a b c d X Y → Side X (restrict H X) → (restrict H X).card = 11 →
    Side Y (restrict H Y) → (restrict H Y).card = 7 →
    Route Y (restrict H Y) D R E k →
    (∀ rank : ℕ → ℕ, Set.InjOn rank R → Pattern R E k rank) →
    CoreCover H (base a b X) D →
    let T := coreSet a b X D
    let G := restrict H T
    T.card = 16 → G.card = 18 + k →
    (∀ x ∈ X, 3 ≤ degree G x ∧ degree G x ≤ G.card - 17) →
    (X.filter fun x => degree G x = 3).card ≤ 2 →
    ¬ Test T X G R E (row H T)

theorem seven_or_eight (cls : SevenClasses) (count : LastShapes.AtMostTwo)
    (check : TestSeven) (last : LastShapes.TestEight) (s : SplitBounds V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (floor15 : Min15 V H) (cx : (restrict H X).card = 11) (cy : (restrict H Y).card = 7) :
    False := by
  obtain ⟨sx,sy⟩ := both s h
  rcases classify_seven cls sy s.cy cy with ⟨D,R,E,k,g,pat⟩|regular
  · obtain ⟨ct,cg,bd,lim⟩ := g.bounds s.toSides h hv hc cx floor15
    exact check _ _ _ _ _ _ _ _ _ _ _ _ h hv hc s.toSides sx cx sy cy g pat
      (s.toSides.route_cover h g.1 s.alphaX ha).1 ct cg bd lim (g.test s.toSides h hv ha)
  · exact LastShapes.exclusion count last s h hv hc ha cx floor15 regular

end FinalSplit

end A401266Lean
