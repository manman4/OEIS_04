import A401266Lean.CubicModel

/-! The extension points of an internal block form a clique. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

noncomputable def extensions (S : Points) (D : Family) (T : Points) : Points :=
  (S \ T).filter fun d => Free D (insert d T)

noncomputable def active (S : Points) (D B : Family) : Family :=
  B.filter fun t => (extensions S D t).Nonempty

variable {S T : Points} {D B : Family} {d e : ℕ}

theorem mem_extensions : d ∈ extensions S D T ↔
    d ∈ S ∧ d ∉ T ∧ Free D (insert d T) := by
  simp only [extensions,mem_filter,mem_sdiff,and_assoc]

theorem mem_active : T ∈ active S D B ↔ T ∈ B ∧ (extensions S D T).Nonempty :=
  mem_filter

variable (h : CubicModel S D B)
include h

theorem active_iff : T ∈ active S D B ↔
    T ∈ B ∧ ∃ W ⊆ S, W.card = 4 ∧ Free D W ∧ T ⊆ W := by
  rw [mem_active]
  constructor
  · rintro ⟨ht,d,hd⟩
    obtain ⟨hs,hn,hf⟩ := mem_extensions.mp hd
    exact ⟨ht,insert d T,insert_subset hs (h.sys.inside _ ht),
      by rw [card_insert_of_notMem hn,h.sys.triple _ ht],hf,subset_insert _ _⟩
  · rintro ⟨ht,W,hs,hc,hf,hw⟩
    have he := card_sdiff_of_subset hw
    rw [hc,h.sys.triple _ ht] at he
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (W \ T).card by omega)
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact ⟨ht,d,mem_extensions.mpr ⟨hs hd,hn,hf.subset (insert_subset hd hw)⟩⟩

theorem active_nonempty : (active S D B).Nonempty := by
  obtain ⟨W,hs,hc,hf⟩ := h.seed
  obtain ⟨t,⟨ht,hw⟩,_⟩ := h.unique W hs hc hf
  exact ⟨t,h.active_iff.mpr ⟨ht,W,hs,hc,hf,hw⟩⟩

theorem clique (ht : T ∈ B) (hd : d ∈ extensions S D T) (he : e ∈ extensions S D T)
    (hn : d ≠ e) : ({d,e} : Points) ∈ D := by
  obtain ⟨ds,dt,df⟩ := mem_extensions.mp hd
  obtain ⟨es,et,ef⟩ := mem_extensions.mp he
  by_contra miss
  have he' : e ∉ insert d T := by simp [hn.symm,et]
  apply h.no_five (insert_subset es (insert_subset ds (h.sys.inside _ ht)))
    (by rw [card_insert_of_notMem he',card_insert_of_notMem dt,h.sys.triple _ ht])
  apply Graph.extend_free h.graph es df
  intro a ha hadj
  have hn' : e ≠ a := fun he => he' (he.symm ▸ ha)
  have hed := (Graph.mem_adj.mp ((mem_insert.mp hadj).resolve_left hn')).2
  rcases mem_insert.mp ha with rfl|ha'
  · exact miss hed
  · exact ef _ hed (insert_subset (mem_insert_of_mem ha') (singleton_subset_iff.mpr
      (mem_insert_self _ _)))

theorem extension_bounds (ht : T ∈ active S D B) :
    1 ≤ (extensions S D T).card ∧ (extensions S D T).card ≤ 4 := by
  obtain ⟨ht,hn⟩ := mem_active.mp ht
  refine ⟨card_pos.mpr hn,?_⟩
  obtain ⟨d,hd⟩ := hn
  have hs : extensions S D T ⊆ Graph.closed D S d := by
    intro e he
    by_cases he' : e = d
    · exact mem_insert.mpr (.inl he')
    exact mem_insert_of_mem (Graph.mem_adj.mpr
      ⟨⟨he',(mem_extensions.mp he).1⟩,h.clique ht hd he (Ne.symm he')⟩)
  exact (card_le_card hs).trans (Graph.closed_size h.graph
    (h.cubic d (mem_extensions.mp hd).1)).le

end A401266Lean.CubicModel
