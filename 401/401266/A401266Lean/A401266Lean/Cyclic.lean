import A401266Lean.CyclicExtension
import A401266Lean.CyclicMaps

/-! Translate the common third point to zero, then rotate a choice of
three pairs into one of the thirty representatives. -/

namespace A401266Lean.Cyclic
open Finset

theorem at_zero {S : Points} (hs : Eight S) :
    ∃ U, Eight U ∧ ∃ P ∈ origin.powersetCard 3, P.biUnion id ⊆ U := by
  obtain ⟨x,hx,h3⟩ := three_pairs complete (by decide) hs.1 hs.2.1 hs.2.2
  obtain ⟨hg,h0⟩ := translate (mem_sdiff.mp hx).1
  let g := shift (19-x)
  have hi : Function.Injective (fun t : Points => t.image g) := by
    intro a b h
    exact Finset.Subset.antisymm ((image_subset_image_iff hg.inj).mp (le_of_eq h))
      ((image_subset_image_iff hg.inj).mp (le_of_eq h.symm))
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq h3
  refine ⟨S.image g,hg.eight hs,rename g P,mem_powersetCard.mpr
    ⟨?_,(card_image_of_injective P hi).trans hc⟩,?_⟩
  · rw [← origin_eq]
    intro q hq
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hq
    obtain ⟨ht,h2,hb⟩ := mem_row.mp (hp hp')
    refine mem_row.mpr ⟨?_,(card_image_of_injective p hg.inj).trans h2,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hg.maps _ (hs.1 (ht hy))
    · have hh : (insert x p).image g ∈ rename g blocks :=
        mem_image.mpr ⟨_,hb,rfl⟩
      have perm : rename g blocks = blocks := hg.perm
      have zero : g x = 0 := h0
      rw [perm,image_insert,zero] at hh
      exact hh
  · intro z hz
    obtain ⟨q,hq,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hq
    exact image_mono g (mem_row.mp (hp hp')).1 hz'

theorem contains_seed {S : Points} (hs : Eight S) :
    ∃ W, Eight W ∧ ∃ t ∈ seeds, t ⊆ W := by
  obtain ⟨U,hu,P,hp,ht⟩ := at_zero hs
  rcases representatives P hp with h | h | h
  · exact ⟨_,hu,_,h,ht⟩
  · exact ⟨_,rotation.eight hu,_,h,image_mono rot ht⟩
  · exact ⟨_,rotation.eight (rotation.eight hu),_,h,image_mono rot (image_mono rot ht)⟩

theorem bound : alpha V blocks ≤ 7 := by
  by_contra! h
  obtain ⟨S,hs,hf,h8⟩ := (le_alpha_iff system).mp (show 8 ≤ alpha V blocks from h)
  obtain ⟨W,hw,t,ht,hsub⟩ := contains_seed (S := S) ⟨hs,hf,h8⟩
  exact cannot_extend ht hw.1 hw.2.1 hw.2.2 hsub

theorem nineteen_upper : f 19 ≤ 7 := by
  simpa [V] using (f_le_alpha system).trans bound

end A401266Lean.Cyclic
