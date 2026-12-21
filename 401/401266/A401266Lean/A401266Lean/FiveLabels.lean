import A401266Lean.FiveDegrees

/-! Labelling the five blocks by the block containing the single point, its two neighbours, and the remaining two blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace FiveCore
variable (g : FiveCore V H)
include g

theorem label : ∃ f : ℕ → Points, (range 5).image f = H ∧
    Five.codes.image (fun t => t.image f) ⊆ V.image (Matching.star H) := by
  obtain ⟨z,hz,h1,h2⟩ := g.unique_single
  obtain ⟨O,ez⟩ := card_eq_one.mp (show (Matching.star H z).card = 1 from h1)
  obtain ⟨ho,zo⟩ := mem_filter.mp (show O ∈ Matching.star H z by rw [ez]; simp)
  obtain ⟨u,v,uv,e⟩ := card_eq_two.mp (show (O.erase z).card = 2 by
    rw [card_erase_of_mem zo,g.sys.triple _ ho])
  obtain ⟨uz,uo⟩ := mem_erase.mp (show u ∈ O.erase z by rw [e]; simp)
  obtain ⟨vz,vo⟩ := mem_erase.mp (show v ∈ O.erase z by rw [e]; simp)
  have hu := g.sys.inside _ ho uo
  have hv := g.sys.inside _ ho vo
  obtain ⟨P,hp,po,eu⟩ := second ho uo (h2 u hu uz)
  obtain ⟨Q,hq,qo,ev⟩ := second ho vo (h2 v hv vz)
  have pq : P ≠ Q := by
    rintro rfl
    exact uv (g.sys.doubles_inj (mem_filter.mpr ⟨hu,h2 u hu uz⟩)
      (mem_filter.mpr ⟨hv,h2 v hv vz⟩) (eu.trans ev.symm))
  have sub : ({O,P,Q} : Family) ⊆ H :=
    insert_subset ho (insert_subset hp (singleton_subset_iff.mpr hq))
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp (show (H \ {O,P,Q}).card = 2 by
    rw [card_sdiff_of_subset sub,card_eq_three.mpr ⟨_,_,_,po.symm,qo.symm,pq,rfl⟩,g.size])
  have ha : A ∈ H \ {O,P,Q} := by rw [eq]; simp
  have hb : B ∈ H \ {O,P,Q} := by rw [eq]; simp
  have core (T : Points) (ht : T ∈ H \ {O,P,Q}) :
      ∀ L ∈ H, L ≠ O → L ≠ T → ({T,L} : Family) ∈ V.image (Matching.star H) := by
    obtain ⟨ht,nt⟩ := mem_sdiff.mp ht
    simp only [mem_insert,mem_singleton,not_or] at nt
    have dis : Disjoint T O := by
      apply disjoint_left.mpr
      intro w wt wo
      have hw : T ∈ Matching.star H w := mem_filter.mpr ⟨ht,wt⟩
      have ow : w ∈ insert z ({u,v} : Points) := by rw [← e,insert_erase zo]; exact wo
      simp only [mem_insert,mem_singleton] at ow
      rcases ow with rfl|rfl|rfl
      · rw [ez,mem_singleton] at hw
        exact nt.1 hw
      · rw [eu,mem_insert,mem_singleton] at hw
        exact nt.2.1 (hw.resolve_left nt.1)
      · rw [ev,mem_insert,mem_singleton] at hw
        exact nt.2.2 (hw.resolve_left nt.1)
    intro L hl lo lt
    exact g.full ho ht nt.1 dis (fun w hw => h2 w (g.sys.inside _ ht hw)
      (fun we => disjoint_left.mp dis hw (we.symm ▸ zo))) hl lo lt
  have aa := mem_sdiff.mp ha
  have bb := mem_sdiff.mp hb
  simp only [mem_insert,mem_singleton,not_or] at aa bb
  let f := fun i : ℕ => if i = 0 then O else if i = 1 then P else if i = 2 then Q
    else if i = 3 then A else B
  refine ⟨f,?_,?_⟩
  · have er : range 5 = ({0,1,2,3,4} : Points) := by decide
    have he := sdiff_union_of_subset sub
    rw [eq] at he
    rw [er,← he]
    ext t
    simp [f]
  · intro t ht
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ht
    simp only [Five.codes,mem_insert,mem_singleton] at hp'
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [image_insert,image_singleton]
    · exact mem_image.mpr ⟨z,hz,ez⟩
    · exact mem_image.mpr ⟨u,hu,eu⟩
    · exact mem_image.mpr ⟨v,hv,ev⟩
    · exact core A ha B bb.1 bb.2.1 ab.symm
    · exact core A ha P hp po (Ne.symm aa.2.2.1)
    · exact core A ha Q hq qo (Ne.symm aa.2.2.2)
    · exact core B hb P hp po (Ne.symm bb.2.2.1)
    · exact core B hb Q hq qo (Ne.symm bb.2.2.2)

end FiveCore

end A401266Lean
