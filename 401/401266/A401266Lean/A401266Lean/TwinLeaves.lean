import A401266Lean.TwinCore
import A401266Lean.RootRows

/-! Each uncovered point of a peripheral row labels an outside pair. Isolation forces the label into the eleven-point side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h hv hc cx

theorem leaves {w u : ℕ} (hw : w ∈ Y \ D) (hu : u ∈ omitted H (coreSet a b X D) w) :
    u ∈ X ∧ 4 ≤ degree (restrict H (coreSet a b X D)) u := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have out : w ∈ V \ coreSet a b X D := by rw [o.outside]; exact hw
  have used : ∀ v ∈ coreSet a b X D, v ∈ neighbors H V w := by
    intro v hv'
    have ne : v ≠ w := by rintro rfl; exact (mem_sdiff.mp out).2 hv'
    exact (h.neighbor_iff ne).mpr (h.full_used hv (s.right_full (sdiff_subset hw))
      (g.core_sub s hv') ne)
  have ut : u ∈ coreSet a b X D := sdiff_subset hu
  obtain ⟨y,hy,ne,ht⟩ := (h.omission_tag out used ut).mp hu
  rw [o.outside] at hy
  have ux : u ∈ X := by
    by_contra nu
    have sub : Y ⊆ V \ X := fun v e => mem_sdiff.mpr
      ⟨sdiff_subset (s.right_sub e),fun p => disjoint_left.mp s.dis p e⟩
    have he : ({u,w,y} : Points) ∈ restrict H (V \ X) :=
      mem_restrict.mpr ⟨ht,insert_subset (mem_sdiff.mpr ⟨g.core_sub s ut,nu⟩)
        (insert_subset (sub (sdiff_subset hw)) (singleton_subset_iff.mpr (sub (sdiff_subset hy))))⟩
    rw [(s.complements h).1] at he
    have uy := (mem_restrict.mp he).2 (mem_insert_self _ _)
    have ud : u ∈ D := (mem_union.mp ut).resolve_left (by rw [o.base_eq]; exact fun e => (mem_sdiff.mp e).2 uy)
    have wm : w ∈ ({u,w,y} : Points) := by simp
    have dif : ({u,w,y} : Points) ≠ D := fun e => (mem_sdiff.mp hw).2 (e ▸ wm)
    exact disjoint_left.mp (g.iso.2 _ he dif) ud (mem_insert_self _ _)
  have pos : 0 < (row H (Y \ D) u).card := card_pos.mpr
    ⟨{w,y},mem_row.mpr ⟨insert_subset hw (singleton_subset_iff.mpr hy),
      card_eq_two.mpr ⟨w,y,ne,rfl⟩,ht⟩⟩
  have eq := o.label_count h hv hc g.sub ux
  dsimp only at eq
  rw [(g.core_size s h hv hc cx).1] at eq
  exact ⟨ux,by split at eq <;> omega⟩

end TwinGroups

end A401266Lean
