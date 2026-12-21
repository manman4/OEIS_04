import A401266Lean.SevenRoutes

/-! Degree conditions and the prescribed adjacencies hold after any injective relabelling, including on the seven outside points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {e : ℕ → ℕ}

theorem restriction (inj : Function.Injective e) (G : Family) (S : Points) :
    restrict (rename e G) (S.image e) = rename e (restrict G S) := by
  ext p
  rw [mem_restrict,rename,rename,mem_image,mem_image]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,sub⟩
    exact ⟨q,mem_restrict.mpr ⟨hq,(image_subset_image_iff inj).mp sub⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,(mem_restrict.mp hq).1,rfl⟩,image_mono e (mem_restrict.mp hq).2⟩

theorem degree_map (inj : Function.Injective e) (G : Family) (i : ℕ) :
    degree (rename e G) (e i) = degree G i := by
  have em (t : Points) : e i ∈ t.image e ↔ i ∈ t := by
    rw [mem_image]
    exact ⟨fun ⟨_,m,eq⟩ => inj eq ▸ m,fun m => ⟨_,m,rfl⟩⟩
  unfold degree rename
  rw [filter_image]
  simp only [em,card_image_of_injective _ (image_injective inj)]

theorem Route.transport (g : Route Y H D R E k) (inj : Function.Injective e) :
    Route (Y.image e) (rename e H) (D.image e) (R.image e) (rename e E) k := by
  unfold Route
  rw [← image_sdiff _ _ inj,restriction inj,sum_image inj.injOn]
  refine ⟨mem_image_of_mem _ g.1,?_,?_,?_⟩
  · simp only [degree_map inj]; exact g.2.1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨m,a1,a2⟩ := g.2.2.1 i hi
    exact ⟨mem_image_of_mem _ m,(degree_map inj _ _).trans a1,(degree_map inj _ _).trans a2⟩
  · intro p hp
    obtain ⟨q,m,rfl⟩ := mem_image.mp hp
    obtain ⟨sub,num,t,ht,st⟩ := g.2.2.2 q m
    exact ⟨image_mono e sub,(card_image_of_injective _ inj).trans num,
      t.image e,mem_image_of_mem _ ht,image_mono e st⟩

end SevenRoutes

end A401266Lean
