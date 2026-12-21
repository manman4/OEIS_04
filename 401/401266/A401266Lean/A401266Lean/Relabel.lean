import A401266Lean.Definitions

/-! Injective relabeling preserves the incidence condition and independence number. -/

namespace A401266Lean
open Finset

def rename (g : ℕ → ℕ) (H : Family) : Family := H.image (fun t => t.image g)

variable {g : ℕ → ℕ} {H : Family} {V S : Points}

theorem System.renameBy (h : System V H) (hg : Function.Injective g) :
    System (V.image g) (rename g H) where
  inside := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact image_mono g (h.inside u hu)
  triple := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact (card_image_of_injective u hg).trans (h.triple u hu)
  linear := by
    intro t ht u hu hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    rw [← image_inter _ _ hg,card_image_of_injective _ hg]
    exact h.linear a ha b hb (fun he => hne (he ▸ rfl))

theorem free_rename (hg : Function.Injective g) :
    Free (rename g H) (S.image g) ↔ Free H S := by
  constructor
  · intro hf t ht hs
    exact hf _ (mem_image_of_mem _ ht) (image_mono g hs)
  · intro hf t ht hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact hf a ha ((image_subset_image_iff hg).mp hs)

theorem alpha_rename (hg : Function.Injective g) :
    alpha (V.image g) (rename g H) = alpha V H := by
  apply le_antisymm
  · refine alpha_le.mpr ?_
    intro s hs hf
    let t := V.filter fun x => g x ∈ s
    have he : t.image g = s := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    rw [← he] at hf ⊢
    rw [card_image_of_injective _ hg]
    exact le_alpha (filter_subset _ _) ((free_rename hg).mp hf)
  · refine alpha_le.mpr ?_
    intro t ht hf
    have he := le_alpha (image_mono g ht) ((free_rename hg).mpr hf)
    rwa [card_image_of_injective _ hg] at he

end A401266Lean
