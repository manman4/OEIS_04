import A401266Lean.Replay

/-! The packing test can be performed after renaming the points. Every target
on the image pulls back, and disjointness concerns pairs, not endpoints. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

open RowSearch

theorem Pack.renameBy {k t : ℕ} (hp : Pack V H k t) (e : Equiv.Perm ℕ) :
    Pack (V.image e) (rename e H) k t := by
  obtain ⟨r,hr,hd⟩ := hp
  have hi := image_injective e.injective
  refine ⟨fun i => rename e (r i),?_,?_⟩
  · intro i
    obtain ⟨hs,sep,hit⟩ := hr i
    refine ⟨?_,?_,?_⟩
    · intro p hm
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      obtain ⟨hc,hn⟩ := mem_filter.mp (hs hq)
      obtain ⟨hq',h2⟩ := mem_powersetCard.mp hc
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_mono _ hq',
        (card_image_of_injective _ e.injective).trans h2⟩,?_⟩
      intro u hu sub
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact hn _ ha ((image_subset_image_iff e.injective).mp sub)
    · intro p hp q hq hpq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
      change Disjoint (a.image e) (c.image e)
      rw [disjoint_iff_inter_eq_empty,← image_inter _ _ e.injective]
      have hh : Disjoint a c := sep ha hc (fun eq => hpq (eq ▸ rfl))
      rw [disjoint_iff_inter_eq_empty.mp hh,image_empty]
    · intro T ht
      obtain ⟨hs,hf,hc⟩ := mem_targets.mp ht
      let S := T.image e.symm
      have he : S.image e = T := by simp [S,image_image,Function.comp_def]
      rw [← he] at hs hf hc
      rw [card_image_of_injective _ e.injective] at hc
      obtain ⟨p,hp,ht⟩ := hit S (mem_targets.mpr
        ⟨(image_subset_image_iff e.injective).mp hs,(free_rename e.injective).mp hf,hc⟩)
      exact ⟨p.image e,mem_image_of_mem _ hp,(image_mono _ ht).trans_eq he⟩
  · intro i j hn
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨c,hc,he⟩ := mem_image.mp hq
    exact disjoint_left.mp (hd i j hn) ha (hi he ▸ hc)

theorem Iso.pack_iff {W : Points} {J : Family} {k t : ℕ} (hi : Iso V H W J) :
    Pack V H k t ↔ Pack W J k t := by
  obtain ⟨e,rfl,rfl⟩ := hi
  refine ⟨fun hp => hp.renameBy e,fun hp => ?_⟩
  have he : rename e.symm (rename e H) = H := by
    simp [rename,image_image,Function.comp_def]
  have ht := hp.renameBy e.symm
  rw [he] at ht
  simpa [image_image,Function.comp_def] using ht

end A401266Lean
