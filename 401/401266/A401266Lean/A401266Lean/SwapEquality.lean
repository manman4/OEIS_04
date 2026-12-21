import A401266Lean.SwapTotals

/-! Consequences of equality in the exchange count. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

def Bridges (D : Family) (T U : Points) : Prop :=
  ∃ a ∈ T \ U, ∃ b ∈ U \ T, ({a,b} : Points) ∈ D ∧
    ∀ i ∈ T \ U, ∀ j ∈ U \ T, ({i,j} : Points) ∈ D → i = a ∧ j = b

variable (h : CubicModel S D B)
include h

theorem touching (ht : T ∈ active S D B) (hu : U ∈ B) (hn : U ≠ T)
    (hi : u ∈ T) (hj : u ∈ U) : U ∈ active S D B ∧ Bridges D T U := by
  have hm : U ∈ outputs S D B T := by
    rw [(h.totals ht).1]
    exact mem_biUnion.mpr ⟨u,hi,mem_others.mpr ⟨hn,hu,hj⟩⟩
  obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hm
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
  have p := h.result_spec (mem_active.mp ht).1 hd hw
  exact ⟨p.activeBlock,p.crossing h⟩

theorem four_split (hs : Q ⊆ S) (hc : Q.card = 4) (hf : Free D Q) :
    (singles S D Q).card = 4 ∧
    ((S \ Q) \ singles S D Q).card = 4 ∧
    (∀ y ∈ S \ Q, (hits D Q y).card ≤ 2) ∧
    ∀ y ∈ (S \ Q) \ singles S D Q, (hits D Q y).card = 2 := by
  obtain ⟨T,⟨ht,hq⟩,_⟩ := h.unique Q hs hc hf
  have ha := h.active_iff.mpr ⟨ht,Q,hs,hc,hf,hq⟩
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (Q \ T).card = 1 by
    rw [card_sdiff_of_subset hq,hc,h.sys.triple _ ht])
  have eq : insert d T = Q := by rw [← singleton_union,← hd,sdiff_union_of_subset hq]
  have dn := (mem_sdiff.mp (show d ∈ Q \ T by rw [hd]; simp)).2
  have hd' : d ∈ extensions S D T :=
    mem_extensions.mpr ⟨hs (eq ▸ mem_insert_self _ _),dn,by rwa [eq]⟩
  have cnt := (h.totals ha).2.2.1 d hd'
  have hi := (h.move_counts ht hd').2
  rw [eq] at hi
  obtain ⟨lo,aux⟩ := h.singles_bound hs hc hf
  have he : (singles S D Q).card = 4 := by omega
  have le := aux he.le
  refine ⟨he,?_,le,?_⟩
  · have sub : singles S D Q ⊆ S \ Q := filter_subset _ _
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset hs,h.size,hc,he]
  · intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have := h.hits_pos hs hc hf hy
    have := le _ hy
    have : (hits D Q y).card ≠ 1 := fun e => hn (mem_singles.mpr ⟨hy,e⟩)
    omega

noncomputable def support (S : Points) (D B : Family) := (active S D B).biUnion id

theorem support_sub : support S D B ⊆ S := by
  intro y hy
  obtain ⟨T,ht,hy⟩ := mem_biUnion.mp hy
  exact h.sys.inside T (mem_active.mp ht).1 hy

theorem support_closed (hu : U ∈ B) (hy : u ∈ support S D B) (hm : u ∈ U) :
    U ∈ active S D B := by
  obtain ⟨T,ht,hi⟩ := mem_biUnion.mp hy
  by_cases hn : U = T
  · rwa [hn]
  exact (h.touching ht hu hn hi hm).1

end A401266Lean.CubicModel
