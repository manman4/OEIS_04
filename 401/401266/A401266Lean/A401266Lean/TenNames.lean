import A401266Lean.TenModel
import A401266Lean.TenAnchors

/-! A numbering takes the explicit representative to the actual side. Transport the choice of three points and the outer pairs, keeping the two number spaces separate. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace TenModel
variable {e : ℕ → ℕ}

structure Names (H : Family) (X D : Points) (e : ℕ → ℕ) : Prop where
  inj : Function.Injective e
  points : side.image e = X
  triples : rename e blocks = restrict H X
  chosen : added.image e = D

theorem choose_names (iso : Iso side blocks X (restrict H X)) :
    ∃ D e, Names H X D e := by
  obtain ⟨e,hp,ht⟩ := iso
  exact ⟨_,e,e.injective,hp,ht,rfl⟩

namespace Names
variable (n : Names H X D e)
include n

theorem flip : Names H X D (e ∘ exchange) := by
  refine ⟨n.inj.comp involutive.injective,?_,?_,?_⟩
  · rw [← image_image,symmetry.1,n.points]
  · calc
      rename (e ∘ exchange) blocks = rename e (rename exchange blocks) := by
        simp only [rename,image_image,Function.comp_def]
      _ = _ := by rw [symmetry.2.2,n.triples]
  · rw [← image_image,symmetry.2.1,n.chosen]

theorem block : D ∈ restrict H X := by
  rw [← n.triples,← n.chosen]
  exact mem_image_of_mem _ counts.2.1

theorem image_mem (p : Points) (i : ℕ) : e i ∈ p.image e ↔ i ∈ p := by
  rw [mem_image]
  exact ⟨fun ⟨_,m,eq⟩ => n.inj eq ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem added_iff : e x ∈ D ↔ x ∈ added := by
  rw [← n.chosen,n.image_mem]

theorem outside : outer.image e = X \ D := by
  rw [← n.points,← n.chosen,← counts.1,image_sdiff _ _ n.inj]

theorem occupied {p : Points} :
    (∃ t ∈ restrict H X, p.image e ⊆ t) ↔ ∃ t ∈ blocks, p ⊆ t := by
  rw [← n.triples]
  simp [rename,image_subset_image_iff n.inj]

theorem degree_at (i : ℕ) : degree (restrict H X) (e i) = degree blocks i := by
  rw [← n.triples]
  unfold degree rename
  rw [filter_image]
  simp only [n.image_mem,card_image_of_injective _ (image_injective n.inj)]

theorem sum_five : ∑ x ∈ D, degree (restrict H X) x = 5 := by
  rw [← n.chosen,sum_image n.inj.injOn]
  simp only [n.degree_at]
  decide +kernel

end Names
end TenModel

end A401266Lean
