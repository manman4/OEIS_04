import A401266Lean.SideSum

/-! Combine the four explicit finite inputs into one reduction to three ordered block counts and local caps on each side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {X Y W : Points}

structure SplitBounds (V : Points) (H : Family) (a b c d : ℕ) (X Y : Points) : Prop
    extends Sides V H a b c d X Y where
  alphaX : alpha X (restrict H X) = 6
  alphaY : alpha Y (restrict H Y) = 6
  counts : let u := (restrict H X).card
           let v := (restrict H Y).card
           (u = 12 ∧ v = 6) ∨ (u = 10 ∧ v = 8) ∨ (u = 11 ∧ v = 7)
  leftCap : ∀ T ⊆ X, T.card = 7 ∨ T.card = 8 → (restrict H T).card + 1 ≤ T.card
  rightCap : ∀ T ⊆ Y, T.card = 7 ∨ T.card = 8 → (restrict H T).card + 2 ≤ T.card
  six : ∀ T ⊆ Y, T.card = 6 → (restrict H T).card ≤ 3

theorem Sides.bounds (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (b17 : Min17 V H) (b15 : Min15 V H) : SplitBounds V H a b c d X Y := by
  obtain ⟨ax,ay,opts⟩ := s.options h hv hc ha b17 b15
  refine ⟨s,ax,ay,opts,?_,fun _ st => h.full_caps hv hc b17 b15 (st.trans s.right_full),?_⟩
  · intro T st sz
    have inc : T ∩ deficient23 V H ⊆ X ∩ deficient23 V H :=
      inter_subset_inter st (Subset.refl _)
    rw [s.inside_low] at inc
    exact h.side_caps hv hc b17 b15 s.opposite (st.trans (s.left_sub.trans sdiff_subset)) inc sz
  · intro T st sz
    have avoid (x : ℕ) (hx : Free (row H (V \ {a,b}) x) Y) : Free (row H T x) T := by
      intro p hp sp
      exact hx p (mem_row.mpr ⟨sp.trans (st.trans s.right_sub),(mem_row.mp hp).2⟩) (sp.trans st)
    exact h.six_on_side hv hc b17 (st.trans s.right_full) sz s.left s.right s.ne
      (avoid _ s.ay) (avoid _ s.byFree)

theorem System.reduce_to_splits (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (one : TestOne) (two : TestTwo) (three : TestThree) (four : TestFour) :
    ∃ a b c d X Y, SplitBounds V H a b c d X Y := by
  have b17 := h.min17 hv ha one two
  have hc := h.blocks83 hv ha b17
  obtain ⟨a,b,c,d,g⟩ := h.square_frame hv hc
  obtain ⟨X,Y,s⟩ := h.sides hv g
  exact ⟨a,b,c,d,X,Y,s.bounds h hv hc ha b17 (h.min15 hv ha one two three four)⟩

end A401266Lean
