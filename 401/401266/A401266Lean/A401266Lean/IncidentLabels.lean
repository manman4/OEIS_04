import A401266Lean.TriangleLeave
import A401266Lean.MixedTest

/-! At a full outside point every omission is explained by a label on an incident
pair. The converse needs no fullness assumption. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def tag (H : Family) (x y z : ℕ) : Prop := ({z,x,y} : Points) ∈ H

namespace System
variable (h : System V H) {z w : ℕ}
include h

theorem tag_unique (ha : tag H x y z) (hb : tag H x y w) (hne : x ≠ y) : z = w := by
  have he := linear_iff_unique_pair.mp h.linear {x,y} (card_eq_two.mpr ⟨_,_,hne,rfl⟩)
    _ ha _ hb (subset_insert _ _) (subset_insert _ _)
  have nz : z ∉ ({x,y} : Points) := by
    intro hm
    have := h.triple _ ha
    rw [insert_eq_of_mem hm,card_eq_two.mpr ⟨x,y,hne,rfl⟩] at this
    contradiction
  exact (mem_insert.mp (he ▸ (mem_insert_self z ({x,y} : Points)) :
    z ∈ ({w,x,y} : Points))).resolve_right nz

theorem omission_tag (hx : x ∈ V \ T)
    (used : ∀ z ∈ T, z ∈ neighbors H V x) (hz : z ∈ T) :
    z ∈ omitted H T x ↔ ∃ y ∈ V \ T, x ≠ y ∧ tag H x y z := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have ne : z ≠ x := by rintro rfl; exact hn hz
  constructor
  · intro hm
    obtain ⟨u,hu,ux,uz⟩ := (h.neighbor_iff ne).mp (used z hz)
    let p := u.erase x
    have cp : p.card = 2 := by unfold p; rw [card_erase_of_mem ux,h.triple _ hu]
    have zp : z ∈ p := mem_erase.mpr ⟨ne,uz⟩
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (p.erase z).card = 1 by rw [card_erase_of_mem zp,cp])
    have eq : p = {z,y} := by rw [← hy,insert_erase zp]
    have yp : y ∈ p := by rw [eq]; simp
    have ny : y ∉ T := by
      intro hyT
      have sub : p ⊆ T := by rw [eq]; exact insert_subset hz (singleton_subset_iff.mpr hyT)
      exact (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨p,mem_row.mpr
        ⟨sub,cp,by unfold p; rwa [insert_erase ux]⟩,zp⟩)
    obtain ⟨yn,yu⟩ := mem_erase.mp yp
    refine ⟨y,mem_sdiff.mpr ⟨h.inside _ hu yu,ny⟩,yn.symm,?_⟩
    unfold tag
    rw [insert_comm,← eq,show insert x p = u from insert_erase ux]
    exact hu
  · rintro ⟨y,hy,nxy,he⟩
    have hp : ({x,y} : Points) ∈ row H (V \ T) z := mem_row.mpr
      ⟨insert_subset (mem_sdiff.mpr ⟨hx,hn⟩) (singleton_subset_iff.mpr hy),
        card_eq_two.mpr ⟨_,_,nxy,rfl⟩,he⟩
    refine mem_sdiff.mpr ⟨hz,?_⟩
    intro hh
    obtain ⟨p,hp',hz'⟩ := mem_biUnion.mp hh
    exact h.label_not_endpoint sdiff_disjoint hz hp (mem_insert_self _ _) hp' hz'

theorem leave_tag (hp : U ∈ unused (restrict H (V \ T)) (V \ T))
    (hf : unused H (V \ T) = ∅) : ∃ z ∈ T, U ∈ row H (V \ T) z := by
  obtain ⟨z,hz,he⟩ := h.outside_label hp (by rw [hf]; simp)
  exact ⟨z,by by_contra hn; exact (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn⟩),he⟩

end System

end A401266Lean
