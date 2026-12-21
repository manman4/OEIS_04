import A401266Lean.CyclicData

namespace A401266Lean.Cyclic
open Finset

structure Symmetry (g : ℕ → ℕ) : Prop where
  inj : Function.Injective g
  maps : ∀ x ∈ V, g x ∈ V
  perm : rename g blocks = blocks

private theorem inj_of_local {g : ℕ → ℕ} (hout : ∀ x, x ∉ V → g x = x)
    (hin : ∀ x ∈ V, g x ∈ V) (hi : ∀ x ∈ V, ∀ y ∈ V, g x = g y → x = y) :
    Function.Injective g := by
  intro x y h
  by_cases hx : x ∈ V
  · by_cases hy : y ∈ V
    · exact hi x hx y hy h
    · exact (hy ((h.trans (hout y hy)) ▸ hin x hx)).elim
  · by_cases hy : y ∈ V
    · exact (hx ((h.symm.trans (hout x hx)) ▸ hin y hy)).elim
    · exact (hout x hx).symm.trans (h.trans (hout y hy))

theorem rotation : Symmetry rot := by
  refine ⟨inj_of_local ?_ ?_ ?_,?_,?_⟩
  · intro x hx
    simp [rot,show ¬ x < 19 by simpa [V] using hx]
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
theorem translations : ∀ r ∈ range 20, rename (shift r) blocks = blocks := by
  decide +kernel

theorem translate {x : ℕ} (hx : x ∈ V) :
    Symmetry (shift (19-x)) ∧ shift (19-x) x = 0 := by
  have h := mem_range.mp hx
  have hr : 19-x ∈ range 20 := mem_range.mpr (by omega)
  refine ⟨⟨inj_of_local ?_ ?_ ?_,?_,translations _ hr⟩,?_⟩
  · intro y hy
    simp [shift,show ¬ y < 19 by simpa [V] using hy]
  · exact (show ∀ r ∈ range 20, ∀ y ∈ V, shift r y ∈ V by decide +kernel) _ hr
  · exact (show ∀ r ∈ range 20, ∀ y ∈ V, ∀ z ∈ V,
      shift r y = shift r z → y = z by decide +kernel) _ hr
  · exact (show ∀ r ∈ range 20, ∀ y ∈ V, shift r y ∈ V by decide +kernel) _ hr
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
