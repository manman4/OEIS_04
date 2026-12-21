import A401266Lean.ShapeScreen

/-! The last finite input is a statement about restrictions on nineteen or twenty vertices. It asserts a nine-point witness after screening, without reference to the independence number of a larger system. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

def Options (F : Family) (X : Points) (a b : ℕ) (D E : Points) (w : ℕ) :=
  ∀ i ∈ kept D E w,
    let N := row F X i
    PairsOn X N ∧ N ⊆ unused (restrict F X) X ∧
    N.card = (if i = w then 3 else 2) ∧
    ∃ l ∈ X, ∃ r ∈ X, l ∉ N.biUnion id ∧ r ∉ N.biUnion id ∧ l ≠ r ∧
      row F (base a b X) i = insert {a,l} (insert {b,r} N)

theorem Pattern.options (m : Pattern Y (restrict H Y) D E w L)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83) :
    Options (restrict H (base a b X ∪ kept D E w)) X a b D E w := by
  intro i hi
  have xb : X ⊆ base a b X := fun _ t => mem_insert_of_mem (mem_insert_of_mem t)
  have xt : X ⊆ base a b X ∪ kept D E w := xb.trans subset_union_left
  have it : i ∈ base a b X ∪ kept D E w := mem_union_right _ hi
  dsimp only
  rw [row_local xt it,restrict_again H xt,row_local subset_union_left it]
  obtain ⟨pairs,sub,_,rest⟩ := s.route_choice h hv hc (m.1 hi)
  refine ⟨pairs,sub,?_,rest⟩
  split
  · subst i; exact (m.internal s h hv hc).2
  · rename_i ne
    exact (m.internal s h hv hc).1 i ((mem_insert.mp hi).resolve_left ne)

def CoreCheck (F : Family) (X : Points) (a b : ℕ) (D : Points) :=
  let T := coreSet a b X D
  let G := restrict F T
  T.card = 16 ∧ G.card = 24 ∧
  (∀ i ∈ X, 3 ≤ degree G i ∧ degree G i ≤ 7) ∧
  (X.filter fun i => degree G i = 3).card ≤ 2

def Entry (F : Family) (X : Points) (a b : ℕ) (D E : Points) (w : ℕ) (L : Points) :=
  let B := base a b X
  let S := kept D E w
  let P := cross D E ∪ links w L
  System (B ∪ S) F ∧ Disjoint B S ∧ B.card = 13 ∧ X.card = 11 ∧
  (restrict F X).card = 11 ∧ alpha X (restrict F X) = 6 ∧
  SideLayers.Local X (restrict F X) ∧ restrict F B = restrict F X ∧
  Options F X a b D E w ∧ CoreCheck F X a b D ∧
  ((E.card = 2 ∧ (B ∪ S).card = 19 ∧ F.card = 45) ∨
   (E.card = 3 ∧ (B ∪ S).card = 20 ∧ F.card = 53)) ∧
  ∃ lab, Labels F X S P lab ∧ Screen F B S P lab ∧
    F = restrict F X ∪ liftRows F S B ∪ P.image (fun p => insert (lab p) p) ∪ inside D E w

def TestEight : Prop :=
  ∀ Y G D E w L, Regular Y G → Layout Y G D E w L →
    ∀ F X a b, a ≠ b → Entry F X a b D E w L →
      (targets (base a b X ∪ kept D E w) F 9).Nonempty

end LastShapes

end A401266Lean
