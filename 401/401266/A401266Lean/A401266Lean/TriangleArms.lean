import A401266Lean.OutsideDegrees

/-! Each of the three triangle vertices has a unique additional partner.
That partner has no further unused pair, so the three partners are distinct. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {D : Points}

namespace System
variable (h : System V H) (profile : TriangleProfile V H D)
include h profile

theorem leaf_partner (hx : x ∈ V \ D) : (missingPartners V H x).card = 1 := by
  obtain ⟨sub,cd,ch,_,hi⟩ := profile
  rw [card_sdiff_of_subset sub] at ch
  unfold missingPartners
  rw [h.unused_degree (mem_sdiff.mp hx).1,hi x hx]
  omega

theorem third_neighbor (hx : x ∈ D) :
    ∃ z ∈ V \ D, missingPartners V H x = insert z (D.erase x) ∧
      missingPartners V H z = {x} := by
  have ds := profile.1
  have cd := profile.2.1
  have ch := profile.2.2.1
  rw [card_sdiff_of_subset ds] at ch
  obtain ⟨dx,ss⟩ := profile.2.2.2.1 x hx
  have size : (missingPartners V H x).card = 3 := by
    unfold missingPartners
    rw [h.unused_degree (ds hx),dx]
    omega
  have ce : (D.erase x).card = 2 := by rw [card_erase_of_mem hx,cd]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (missingPartners V H x \ D.erase x).card by
    rw [card_sdiff_of_subset ss,size,ce]; decide)
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨ne,zv⟩ := mem_erase.mp (mem_sdiff.mp hz).1
  have out : z ∈ V \ D := mem_sdiff.mpr ⟨zv,fun hd => hn (mem_erase.mpr ⟨ne,hd⟩)⟩
  have back := (h.missing_symm (ds hx) zv).mp hz
  refine ⟨z,out,(eq_of_subset_of_card_le (insert_subset hz ss) ?_).symm,
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr back) ?_).symm⟩
  · rw [card_insert_of_notMem hn,ce,size]
  · rw [h.leaf_partner profile out,card_singleton]

theorem arms :
    ∃ f : ℕ → ℕ, D.image f ⊆ V \ D ∧ Set.InjOn f D ∧
      ∀ x ∈ D, missingPartners V H x = insert (f x) (D.erase x) ∧
        missingPartners V H (f x) = {x} := by
  choose! f hf ht hh using fun x hx => h.third_neighbor profile (x := x) hx
  refine ⟨f,?_,?_,fun x hx => ⟨ht x hx,hh x hx⟩⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hf x hx
  · intro a ha b hb he
    have ea := hh a ha
    rw [he,hh b hb] at ea
    simpa using ea.symm

end System

end A401266Lean
