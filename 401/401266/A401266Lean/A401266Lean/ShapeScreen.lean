import A401266Lean.ShapeGrow
import A401266Lean.BothSides

/-! Local screening before the final independent-set check. It uses at most four retained vertices at once, and excludes actual internal blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L J I : Points} {lab : Points → ℕ}

def Screen (F : Family) (B S : Points) (P : Family) (lab : Points → ℕ) :=
  ∀ J ⊆ S, J.card ≤ 4 → Free F J →
    ∀ I ∈ targets B (restrict F B) (9 - J.card),
      rowHit (row F B) J I ∨ ∃ p ∈ P, p ⊆ J ∧ lab p ∈ I

theorem row_local (sub : B ⊆ T) (hx : x ∈ T) :
    row (restrict H T) B x = row H B x := by
  ext p
  simp only [mem_row,mem_restrict]
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2.1⟩,fun t => ⟨t.1,t.2.1,t.2.2,
    insert_subset hx (t.1.trans sub)⟩⟩

theorem Labels.localize (ok : Labels H X S G lab) (xb : X ⊆ B) :
    Labels (restrict H (B ∪ S)) X S G lab := by
  intro p hp
  obtain ⟨lx,mem⟩ := ok p hp
  exact ⟨lx,by rw [row_local subset_union_right (mem_union_left _ (xb lx))]; exact mem⟩

theorem Pattern.screen (m : Pattern Y (restrict H Y) D E w L)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (ok : Labels H X (kept D E w) (cross D E ∪ links w L) lab) :
    let B := base a b X
    let S := kept D E w
    Screen (restrict H (B ∪ S)) B S (cross D E ∪ links w L) lab := by
  have o : Oriented V H a b c d Y X := Or.inr s
  intro B S J js _ fj I mi
  rw [restrict_again H subset_union_left,o.base_blocks h] at mi
  have f := (free_restrict (js.trans subset_union_right)).mp fj
  by_cases hit : rowHit (row H B) J I
  · obtain ⟨i,ij,p,hp,sub⟩ := hit
    exact Or.inl ⟨i,ij,p,by rw [row_local subset_union_left (mem_union_right _ (js ij))]; exact hp,sub⟩
  · exact Or.inr (m.test s h hv ha ok js f mi hit)

theorem Screen.single (t : Screen H B S G lab) (ok : Labels H X S G lab)
    (h : System V H) (hx : x ∈ S) (hi : I ∈ targets B (restrict H B) 8) :
    ∃ p ∈ row H B x, p ⊆ I := by
  rcases t {x} (singleton_subset_iff.mpr hx) (by simp) (h.small_free (by simp)) I
      (by simpa using hi) with ⟨i,im,p,hp,sub⟩|⟨p,hp,sub,_⟩
  · rw [mem_singleton.mp im] at hp
    exact ⟨p,hp,sub⟩
  · have le := card_le_card sub
    rw [(mem_row.mp (ok p hp).2).2.1,card_singleton] at le
    omega

end LastShapes

end A401266Lean
