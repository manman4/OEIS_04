import A401266Lean.RouteSelections

/-! The first generator tests whole targets. The second groups them by
the anchors present and tests the internal subset and anchor partners. -/

namespace A401266Lean.RouteSelections
open Finset

variable {X : Points} {H : Family} {p q : Pick} {t : Grid}
  {a b w k : ℕ} {L : List Points}

def whole (H : Family) (X : Points) (a b n : ℕ) (p q : Pick) :=
  ∀ I ∈ targets (base a b X) H n,
    ¬ (Free (edges a b p) I ∧ Free (edges a b q) I)

def misses (a b : ℕ) (p : Pick) (U W : Points) :=
  Free p.1 U ∧ (a ∈ W → p.2.1 ∉ U) ∧ (b ∈ W → p.2.2 ∉ U)

def grouped (H : Family) (X : Points) (a b n : ℕ) (p q : Pick) :=
  ∀ U W : Points, U ⊆ X → Free H U → W ⊆ {a,b} →
    ((U.card = n - 2 ∧ W = {a,b}) ∨ (n = 7 ∧ U.card = 6 ∧ W.card = 1)) →
    ¬ (misses a b p U W ∧ misses a b q U W)

def tests (check : ℕ → Pick → Pick → Prop) (a b : ℕ) (t : Grid) :=
  let u := t.1
  let v := t.2.1
  let z := t.2.2
  Disjoint (edges a b u) (edges a b v) ∧ Disjoint (edges a b v) (edges a b z) ∧
    Disjoint (edges a b u) (edges a b z) ∧ check 8 u u ∧ check 8 v v ∧ check 8 z z ∧
      check 7 u v ∧ check 7 u z ∧ check 7 v z

variable (ne : a ≠ b) (away : Disjoint X ({a,b} : Points))
    (inside : ∀ t ∈ H, t ⊆ X) (hx : alpha X H ≤ 6)
    (bound : X ⊆ range w) (el : L.toFinset = unused H X)

include away bound el in
private theorem miss {U W : Points} (hp : p ∈ choices X L.toFinset k w)
    (su : U ⊆ X) (sw : W ⊆ ({a,b} : Points)) :
    Free (edges a b p) (U ∪ W) ↔ misses a b p U W := by
  rw [el] at hp
  obtain ⟨_,_,l,r,m,_⟩ := (mem_choices bound).mp hp
  exact CheckTriangles.misses_row_local away m.sub l r su sw

include ne away inside hx bound el

theorem check_iff {i j n : ℕ} (hp : p ∈ choices X L.toFinset i w)
    (hq : q ∈ choices X L.toFinset j w) (hn : n = 7 ∨ n = 8) :
    whole H X a b n p q ↔ grouped H X a b n p q := by
  constructor
  · intro test U W su fu sw sz
    have e := test (U ∪ W) ((anchor_target_local ne away inside hx hn).mpr ⟨U,W,rfl,su,fu,sw,sz⟩)
    rwa [miss away bound el hp su sw,miss away bound el hq su sw] at e
  · intro test I hi
    obtain ⟨U,W,rfl,su,fu,sw,sz⟩ := (anchor_target_local ne away inside hx hn).mp hi
    rw [miss away bound el hp su sw,miss away bound el hq su sw]
    exact test U W su fu sw sz

theorem tests_iff (ht : t ∈ grids X L k w) :
    tests (whole H X a b) a b t ↔ tests (grouped H X a b) a b t := by
  obtain ⟨u,vz⟩ := mem_product.mp ht
  obtain ⟨v,z⟩ := mem_product.mp vz
  have seven : 7 = 7 ∨ 7 = (8:ℕ) := Or.inl rfl
  have eight : 8 = 7 ∨ 8 = (8:ℕ) := Or.inr rfl
  simp only [tests,check_iff ne away inside hx bound el u u eight,check_iff ne away inside hx bound el v v eight,
    check_iff ne away inside hx bound el z z eight,check_iff ne away inside hx bound el u v seven,
    check_iff ne away inside hx bound el u z seven,check_iff ne away inside hx bound el v z seven]

end A401266Lean.RouteSelections
