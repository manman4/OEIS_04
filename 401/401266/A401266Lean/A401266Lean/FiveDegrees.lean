import A401266Lean.FivePattern

/-! One point has degree one. Every block disjoint from its block meets the other three blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure FiveCore (V : Points) (H : Family) : Prop where
  sys : System V H
  order : V.card = 8
  size : H.card = 5
  cap : ∀ x ∈ V, degree H x ≤ 2

namespace FiveCore
variable (g : FiveCore V H)
include g

theorem unique_single :
    ∃ z ∈ V, degree H z = 1 ∧ ∀ w ∈ V, w ≠ z → degree H w = 2 := by
  have total := g.sys.degree_sum
  rw [g.size] at total
  have ex : ∃ z ∈ V, degree H z ≠ 2 := by
    by_contra! hn
    rw [sum_const_nat hn,g.order] at total
    omega
  obtain ⟨z,hz,hn⟩ := ex
  have two := g.cap _ hz
  have bound (W : Points) (hs : W ⊆ V) : ∑ a ∈ W, degree H a ≤ W.card * 2 := by
    simpa using sum_le_sum (s:=W) (f:=degree H) (g:=fun _ => 2)
      (fun a ha => g.cap _ (hs ha))
  have h1 := bound (V.erase z) (erase_subset _ _)
  rw [card_erase_of_mem hz,g.order] at h1
  have e := add_sum_erase V (degree H) hz
  refine ⟨z,hz,by omega,?_⟩
  intro w hw ne
  have hw' := mem_erase.mpr ⟨ne,hw⟩
  have e' := add_sum_erase (V.erase z) (degree H) hw'
  have h2 := bound ((V.erase z).erase w) ((erase_subset _ _).trans (erase_subset _ _))
  rw [card_erase_of_mem hw',card_erase_of_mem hz,g.order] at h2
  have := g.cap _ hw
  omega

omit g in
theorem second (ht : T ∈ H) (hx : x ∈ T) (hd : degree H x = 2) :
    ∃ B ∈ H, B ≠ T ∧ Matching.star H x = {T,B} := by
  have htx : T ∈ Matching.star H x := mem_filter.mpr ⟨ht,hx⟩
  obtain ⟨B,he⟩ := card_eq_one.mp (show ((Matching.star H x).erase T).card = 1 by
    rw [card_erase_of_mem htx,show (Matching.star H x).card = 2 from hd])
  have hb := mem_erase.mp (show B ∈ (Matching.star H x).erase T by rw [he]; simp)
  exact ⟨B,(mem_filter.mp hb.2).1,hb.1,by rw [← insert_erase htx,he]⟩

theorem full {O B : Points} (ho : O ∈ H) (ht : T ∈ H) (nt : T ≠ O)
    (dis : Disjoint T O) (hd : ∀ z ∈ T, degree H z = 2)
    (hb : B ∈ H) (bn : B ≠ O) (bt : B ≠ T) :
    ({T,B} : Family) ∈ V.image (Matching.star H) := by
  let W := (H.erase O).erase T
  let f := fun b : Points => insert T ({b} : Family)
  have sub : T.image (Matching.star H) ⊆ W.image f := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,ne,he⟩ := second ht hz (hd _ hz)
    have nb : b ≠ O := by
      rintro rfl
      exact disjoint_left.mp dis hz (mem_filter.mp
        (show b ∈ Matching.star H z by rw [he]; simp)).2
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨ne,mem_erase.mpr ⟨nb,hb⟩⟩,he.symm⟩
  have inj : Set.InjOn (Matching.star H) T := fun z hz w hw =>
    g.sys.doubles_inj (mem_filter.mpr ⟨g.sys.inside _ ht hz,hd _ hz⟩)
      (mem_filter.mpr ⟨g.sys.inside _ ht hw,hd _ hw⟩)
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨nt,ht⟩),card_erase_of_mem ho,g.size,
      card_image_of_injOn inj,g.sys.triple _ ht]))
  refine image_mono (Matching.star H) (g.sys.inside _ ht) ?_
  rw [eq]
  exact mem_image.mpr ⟨B,mem_erase.mpr ⟨bt,mem_erase.mpr ⟨bn,hb⟩⟩,rfl⟩

end FiveCore

end A401266Lean
