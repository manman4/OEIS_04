import A401266Lean.FiveLabels

/-! Bijections with the incidence table preserve the possibility of completing a two-point choice to a cover. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Five

structure Model (V : Points) (H : Family) (f : ℕ → Points) (l : ℕ → Points) : Prop where
  blocks : (range 5).image f = H
  points : V.image l = codes
  inj : Set.InjOn l V
  blockInj : Set.InjOn f (range 5)
  star : ∀ x ∈ V, (l x).image f = Matching.star H x

theorem lift_inj {f : ℕ → Points} {A B : Points} (hi : Set.InjOn f (range 5))
    (ha : A ⊆ range 5) (hb : B ⊆ range 5) (he : A.image f = B.image f) : A = B := by
  apply coe_injective
  apply hi.image (show (A : Set ℕ) ⊆ ↑(range 5) from ha) (show (B : Set ℕ) ⊆ ↑(range 5) from hb)
  rw [← coe_image,← coe_image,he]

theorem model (g : FiveCore V H) : ∃ f l, Model V H f l := by
  classical
  obtain ⟨f,hf,sub⟩ := g.label
  have fi : Set.InjOn f (range 5) := card_image_iff.mp (by rw [hf,g.size,card_range])
  have ci : Set.InjOn (fun t : Points => t.image f) codes :=
    fun _ ha _ hb he => lift_inj fi (codes_sub _ ha) (codes_sub _ hb) he
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by
    rw [card_image_of_injOn ci,codes_size,g.order]))
  have si : Set.InjOn (Matching.star H) V := card_image_iff.mp (by
    rw [← eq,card_image_of_injOn ci,codes_size,g.order])
  have ex : ∀ x : ℕ, ∃ t : Points, x ∈ V → t ∈ codes ∧ t.image f = Matching.star H x := by
    intro x
    by_cases hx : x ∈ V
    · have hm := mem_image_of_mem (Matching.star H) hx
      rw [← eq] at hm
      obtain ⟨t,ht,ht'⟩ := mem_image.mp hm
      exact ⟨t,fun _ => ⟨ht,ht'⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  let l := fun x => Classical.choose (ex x)
  have hl (x : ℕ) (hx : x ∈ V) : l x ∈ codes ∧ (l x).image f = Matching.star H x :=
    Classical.choose_spec (ex x) hx
  have li : Set.InjOn l V := by
    intro a ha b hb e
    apply si ha hb
    rw [← (hl a ha).2,← (hl b hb).2,e]
  refine ⟨f,l,hf,eq_of_subset_of_card_le ?_ ?_,li,fi,fun x hx => (hl x hx).2⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact (hl _ ha).1
  · rw [card_image_of_injOn li,g.order,codes_size]

namespace Model
variable {f l : ℕ → Points} (m : Model V H f l)
include m

theorem code (hx : x ∈ V) : l x ∈ codes := m.points ▸ mem_image_of_mem l hx

theorem cover {z : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    Covers H {x,y,z} ↔ l x ∪ l y ∪ l z = range 5 := by
  have e : (l x ∪ l y ∪ l z).image f =
      Matching.star H x ∪ Matching.star H y ∪ Matching.star H z := by
    rw [image_union,image_union,m.star _ hx,m.star _ hy,m.star _ hz]
  have sub := union_subset (union_subset (codes_sub _ (m.code hx)) (codes_sub _ (m.code hy)))
    (codes_sub _ (m.code hz))
  constructor
  · intro hc
    apply lift_inj m.blockInj sub Subset.rfl
    rw [e,m.blocks]
    ext t
    simp only [mem_union,Matching.star,mem_filter]
    constructor
    · rintro ((h|h)|h) <;> exact h.1
    intro ht
    obtain ⟨w,hw,hm⟩ := hc _ ht
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl <;> tauto
  · intro he t ht
    rw [he,m.blocks] at e
    rw [e] at ht
    simp only [mem_union,Matching.star,mem_filter] at ht
    rcases ht with (h|h)|h
    · exact ⟨x,h.2,by simp⟩
    · exact ⟨y,h.2,by simp⟩
    · exact ⟨z,h.2,by simp⟩

theorem failure (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    bad (l x) (l y) ↔ ¬ ∃ z ∈ V, Covers H {x,y,z} := by
  unfold bad
  rw [fail_iff _ (m.code hx) _ (m.code hy) (fun e => ne (m.inj hx hy e))]
  apply not_congr
  constructor
  · rintro ⟨c,hc,he⟩
    rw [← m.points] at hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    exact ⟨z,hz,(m.cover hx hy hz).mpr he⟩
  · rintro ⟨z,hz,hc⟩
    exact ⟨l z,m.code hz,(m.cover hx hy hz).mp hc⟩

end Model
end Five

end A401266Lean
