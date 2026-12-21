import A401266Lean.ShapeRanks
import A401266Lean.SelectedCover
import A401266Lean.MixedTest

/-! An independent selection can contain neither the initial triple nor, in the star, the last point with both extras. These are the only internal obstructions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L J I : Points}

theorem Pattern.free_iff (m : Pattern Y (restrict H Y) D E w L) (js : J ⊆ kept D E w) :
    Free H J ↔ ¬ D ⊆ J ∧ (E.card = 2 → w ∈ J → ¬ E ⊆ J) := by
  obtain ⟨sy,_,_,_,_,_,_,eq,_⟩ := m
  rw [← free_restrict js,← restrict_again H sy,eq]
  by_cases ce : E.card = 2
  · simp [Free,inside,ce,insert_subset_iff]
  · simp [Free,inside,ce]

theorem Pattern.test_free (m : Pattern Y (restrict H Y) D E w L) (js : J ⊆ kept D E w)
    (jd : (J ∩ D).card ≤ 2) (je : E.card = 2 → w ∈ J → (J ∩ E).card ≤ 1) :
    Free H J := by
  rw [m.free_iff js]
  constructor
  · intro sub
    rw [inter_eq_right.mpr sub,m.2.1] at jd
    omega
  · intro ce wj sub
    have le := je ce wj
    rw [inter_eq_right.mpr sub,ce] at le
    omega

theorem Pattern.star_block (m : Pattern Y G D E w L) (ce : E.card = 2) :
    insert w E ∈ G ∧ ∃ i ∈ D, links w L = {({w,i} : Points)} := by
  obtain ⟨_,_,_,_,shape,_,_,eq,_⟩ := m
  constructor
  · have t : insert w E ∈ restrict G (kept D E w) := by rw [eq]; simp [inside,ce]
    exact (mem_restrict.mp t).1
  · rcases shape with ⟨_,i,hi,rfl⟩|⟨sz,_⟩
    · exact ⟨i,hi,by simp [links]⟩
    · omega

end LastShapes

end A401266Lean
