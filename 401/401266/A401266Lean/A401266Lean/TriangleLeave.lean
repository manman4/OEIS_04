import A401266Lean.TriangleArms

/-! The two vertices outside the triangle and its three leaves form the last edge.
All neighborhoods below refer to pairs unused in the restricted system. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def TriangleLeave (V : Points) (H : Family) : Prop :=
  ∃ (D : Points) (f : ℕ → ℕ), TriangleProfile V H D ∧
    D.image f ⊆ V \ D ∧ Set.InjOn f D ∧
    (∀ x ∈ D, missingPartners V H x = insert (f x) (D.erase x) ∧
      missingPartners V H (f x) = {x}) ∧
    ∃ a b : ℕ, a ≠ b ∧ (V \ D) \ D.image f = {a,b} ∧
      missingPartners V H a = {b} ∧ missingPartners V H b = {a}

theorem System.triangle_leave (h : System V H) {D : Points}
    (profile : TriangleProfile V H D) : TriangleLeave V H := by
  obtain ⟨f,sub,hi,arm⟩ := h.arms profile
  let C := (V \ D) \ D.image f
  have ce : C.card = 2 := by
    unfold C
    rw [card_sdiff_of_subset sub,card_image_of_injOn hi,
      profile.2.2.1,profile.2.1]
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp ce
  have last (x y : ℕ) (he : C = {x,y}) :
      missingPartners V H x = {y} := by
    have hx : x ∈ C := by rw [he]; simp
    obtain ⟨hd,hf⟩ := mem_sdiff.mp hx
    obtain ⟨xv,xd⟩ := mem_sdiff.mp hd
    obtain ⟨z,hz⟩ := card_eq_one.mp (h.leaf_partner profile hd)
    have hm : z ∈ missingPartners V H x := by rw [hz]; simp
    obtain ⟨nz,zv⟩ := mem_erase.mp (mem_sdiff.mp hm).1
    have back := (h.missing_symm xv zv).mp hm
    have zd : z ∉ D := by
      intro hzd
      rw [(arm z hzd).1] at back
      rcases mem_insert.mp back with hx | hx
      · exact hf (hx.symm ▸ mem_image_of_mem _ hzd)
      · exact xd (mem_erase.mp hx).2
    have zf : z ∉ D.image f := by
      intro hzf
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hzf
      rw [(arm w hw).2,mem_singleton] at back
      exact xd (back.symm ▸ hw)
    have hc : z ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zv,zd⟩,zf⟩
    rw [he,mem_insert,mem_singleton] at hc
    rwa [← hc.resolve_left nz]
  exact ⟨D,f,profile,sub,hi,arm,a,b,ne,eq,last a b eq,last b a (by rw [eq,pair_comm])⟩

theorem System.sixteen_rows (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hb : Min17 V H) (hs : T ⊆ V) (ht : T.card = 15) (hq : deficient23 V H ⊆ T)
    (he : (restrict H T).card = 16) :
    TriangleLeave (V \ T) (restrict H (V \ T)) := by
  obtain ⟨_,D,hp⟩ := h.outside_degrees hv hc hb hs ht hq he
  exact (h.restrictTo _).triangle_leave hp

end A401266Lean
