import A401266Lean.ShapePattern

/-! The omitted vertices are full and span no triple. Counting by deleting them gives the size of the final restriction independently of how it is encoded. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

theorem omissions : restrict star (points \ kept sd se 9) = ∅ ∧
    restrict tri (points \ kept td te 9) = ∅ := by decide +kernel

def Layout (Y : Points) (G : Family) (D E : Points) (w : ℕ) (L : Points) : Prop :=
  Pattern Y G D E w L ∧ restrict G (Y \ kept D E w) = ∅

theorem layout_map (g : Layout Y G D E w L) (inj : Function.Injective e) :
    Layout (Y.image e) (rename e G) (D.image e) (E.image e) (e w) (L.image e) := by
  refine ⟨g.1.map inj,?_⟩
  have eq : kept (D.image e) (E.image e) (e w) = (kept D E w).image e := by
    simp [kept,image_union]
  rw [eq,← image_sdiff _ _ inj,restriction inj,g.2]
  simp [rename]

theorem cases_of_regular (count : AtMostTwo) (g : Regular Y G) :
    ∃ D E w L, Layout Y G D E w L := by
  rcases classify count g with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · exact ⟨_,_,_,_,layout_map ⟨patterns.1,omissions.1⟩ e.injective⟩
  · exact ⟨_,_,_,_,layout_map ⟨patterns.2,omissions.2⟩ e.injective⟩

theorem Layout.sizes (m : Layout Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) :
    let T := base a b X ∪ kept D E w
    (E.card = 2 ∧ T.card = 19 ∧ (restrict H T).card = 45) ∨
    (E.card = 3 ∧ T.card = 20 ∧ (restrict H T).card = 53) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨sub,dc,sep,nw,shape,_⟩ := m.1
  let U := Y \ kept D E w
  have diff : V \ U = base a b X ∪ kept D E w := by
    rw [o.base_eq]
    have sv := sub.trans o.inside
    ext i
    simp only [U,mem_union,mem_sdiff]
    grind
  have small : restrict H U = ∅ := by
    rw [← restrict_again H (show U ⊆ Y from sdiff_subset)]
    exact m.2
  have full : U ⊆ fullPoints V H := sdiff_subset.trans s.right_full
  have cnt := h.complement_count U
  rw [full_sum full,h.full_pairs hv full,small,card_empty,hc] at cnt
  have us : U.card = 10 - (3 + E.card + 1) := by
    unfold U
    rw [card_sdiff_of_subset sub,s.cy,kept,card_insert_of_notMem nw,card_union_of_disjoint sep,dc]
  dsimp only
  rw [← diff,card_sdiff_of_subset (full_sub full),hv]
  rcases shape with ⟨ez,_⟩|⟨ez,_⟩
  · have four : U.card = 4 := by omega
    rw [four,show Nat.choose 4 2 = 6 by decide] at cnt
    exact .inl ⟨ez,by omega,by omega⟩
  · have three : U.card = 3 := by omega
    rw [three,show Nat.choose 3 2 = 3 by decide] at cnt
    exact .inr ⟨ez,by omega,by omega⟩

end LastShapes

end A401266Lean
