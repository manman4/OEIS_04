import A401266Lean.ShapeInput

/-! A putative counterexample of either last shape supplies an entry for the finite test. Only the classification bound and the actual outcome of that test are inputs to the last step. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

theorem lift_local :
    liftRows (restrict H (B ∪ S)) S B = liftRows H S B := by
  unfold liftRows
  apply biUnion_congr rfl
  intro i hi
  rw [row_local subset_union_left (mem_union_right _ hi)]

theorem Layout.entry (m : Layout Y (restrict H Y) D E w L)
    (s : SplitBounds V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    (hc : H.card = 83) (ha : alpha V H ≤ 8) (cx : (restrict H X).card = 11)
    (floor15 : Min15 V H) :
    Entry (restrict H (base a b X ∪ kept D E w)) X a b D E w L := by
  have o : Oriented V H a b c d Y X := Or.inr s.toSides
  have xb : X ⊆ base a b X := fun _ t => mem_insert_of_mem (mem_insert_of_mem t)
  have xt : X ⊆ base a b X ∪ kept D E w := xb.trans subset_union_left
  have ct : coreSet a b X D ⊆ base a b X ∪ kept D E w :=
    union_subset_union (Subset.refl _) (fun _ t => mem_insert_of_mem (mem_union_left _ t))
  have loc : SideLayers.Local X (restrict H X) := by
    refine ⟨?_,by rw [s.cx]; simp⟩
    intro Z zx sz
    rw [restrict_again H zx,if_neg (by rw [s.cx]; decide)]
    exact s.leftCap Z zx sz
  unfold Entry
  dsimp only
  rw [restrict_again H xt,restrict_again H subset_union_left,lift_local]
  refine ⟨h.restrictTo _,o.separate m.1.1,by rw [o.base_size,s.cx],s.cx,cx,s.alphaX,loc,
    o.base_blocks h,m.1.options s.toSides h hv hc,?_,m.sizes s.toSides h hv hc,?_⟩
  · unfold CoreCheck
    dsimp only
    rw [restrict_again H ct]
    exact m.1.core s.toSides h hv hc cx floor15
  · obtain ⟨lab,ok,eq⟩ := m.record s.toSides h hv
    exact ⟨lab,Labels.localize ok xb,m.1.screen s.toSides h hv ha ok,eq⟩

theorem exclusion (count : AtMostTwo) (check : TestEight)
    (s : SplitBounds V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    (hc : H.card = 83) (ha : alpha V H ≤ 8) (cx : (restrict H X).card = 11)
    (floor15 : Min15 V H) (g : Regular Y (restrict H Y)) : False := by
  have o : Oriented V H a b c d Y X := Or.inr s.toSides
  obtain ⟨D,E,w,L,m⟩ := cases_of_regular count g
  have sub : base a b X ∪ kept D E w ⊆ V :=
    union_subset (by rw [o.base_eq]; exact sdiff_subset) (m.1.1.trans o.inside)
  obtain ⟨I,hi⟩ := check _ _ _ _ _ _ g m _ _ _ _ s.ne (m.entry s h hv hc ha cx floor15)
  have := NineColumns.witness sub hi
  omega

end LastShapes

end A401266Lean
