import A401266Lean.CyclicData

namespace A401266Lean.Cyclic
open Finset

structure Symmetry (g : ℕ → ℕ) : Prop where
  inj : Function.Injective g
  maps : ∀ x ∈ V, g x ∈ V
  perm : rename g blocks = blocks

theorem rotation : Symmetry rot := by
  have hr : ∀ x ∈ V, rot (rot (rot x)) = x := by decide +kernel
  have hr' : ∀ x, rot (rot (rot x)) = x := by
    intro x
    by_cases hx : x < 19
    · exact hr _ (mem_range.mpr hx)
    · simp [rot,hx]
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro a b h
  exact (hr' a).symm.trans ((congrArg (fun y => rot (rot y)) h).trans (hr' b))

theorem shift_comp (r s x : ℕ) :
    shift r (shift s x) = shift ((s+r)%19) x := by
  by_cases h : x < 19
  · have hh : (x+s)%19 < 19 := Nat.mod_lt _ (by decide)
    simp only [shift,if_pos h,if_pos hh,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  · simp [shift,h]

theorem shift_inj (r : ℕ) : Function.Injective (shift r) := by
  have inv : ∀ x, shift (19-r%19) (shift r x) = x := by
    intro x
    have hz : (r+(19-r%19))%19 = 0 := by omega
    rw [shift_comp,hz]
    by_cases hx : x < 19
    · simp [shift,hx,Nat.mod_eq_of_lt hx]
    · simp [shift,hx]
  intro a b h
  exact (inv a).symm.trans ((congrArg (shift (19-r%19)) h).trans (inv b))

theorem translations (r : ℕ) : rename (shift r) blocks = blocks := by
  have hi : Function.Injective (fun t : Points => t.image (shift r)) := by
    intro a b h
    exact Finset.Subset.antisymm ((image_subset_image_iff (shift_inj r)).mp (le_of_eq h))
      ((image_subset_image_iff (shift_inj r)).mp (le_of_eq h.symm))
  apply eq_of_subset_of_card_le _ (card_image_of_injective blocks hi).ge
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨s,_,hu⟩ := mem_biUnion.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  refine mem_biUnion.mpr ⟨(s+r)%19,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [image_image,show shift r ∘ shift s = shift ((s+r)%19) by funext x; exact shift_comp r s x]
  exact mem_image.mpr ⟨_,hw,rfl⟩

theorem translate {x : ℕ} (hx : x ∈ V) :
    Symmetry (shift (19-x)) ∧ shift (19-x) x = 0 := by
  have h := mem_range.mp hx
  refine ⟨⟨shift_inj _,?_,translations _⟩,?_⟩
  · intro y hy
    rw [shift,if_pos (mem_range.mp hy)]
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · simp [shift,h,show x + (19-x) = 19 by omega]

def Eight (S : Points) := S ⊆ V ∧ Free blocks S ∧ S.card = 8

theorem Symmetry.eight {g : ℕ → ℕ} (hg : Symmetry g) {S : Points} (hs : Eight S) :
    Eight (S.image g) := by
  have hf := (free_rename hg.inj).mpr hs.2.1
  rw [hg.perm] at hf
  refine ⟨?_,hf,(card_image_of_injective _ hg.inj).trans hs.2.2⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hg.maps _ (hs.1 hy)

end A401266Lean.Cyclic
