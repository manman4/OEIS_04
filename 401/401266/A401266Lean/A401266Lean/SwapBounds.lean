import A401266Lean.SwapRecovery

/-! Bounds on the two fibres of the exchange relation. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

noncomputable def partners (S : Points) (D : Family) (T : Points) (w : ℕ) :=
  (extensions S D T).filter (fun d => w ∈ moves S D T d)

variable (h : CubicModel S D B)
include h

theorem at_most_three (ht : T ∈ B) (hd : d ∈ extensions S D T) :
    (moves S D T d).card ≤ 3 := by
  have le : (moves S D T d).card ≤ degree B d := by
    apply card_le_card_of_injOn (result S D B T d)
    · intro w hw
      have p := h.result_spec ht hd hw
      obtain ⟨t,_,he⟩ := p.form
      exact mem_filter.mpr ⟨(mem_active.mp p.activeBlock).1,by rw [he]; simp⟩
    · intro w hw y hy he
      exact (h.recover_result ht hd hw hd hy he).2
  have := h.counts _ (mem_extensions.mp hd).1
  omega

theorem at_most_two (ht : T ∈ B) (hw : w ∈ singles S D T) :
    (partners S D T w).card ≤ 2 := by
  obtain ⟨u,hu⟩ := card_eq_one.mp (mem_singles.mp hw).2
  obtain ⟨ut,uw⟩ := mem_hits.mp (show u ∈ hits D T w by rw [hu]; simp)
  have pick : ∀ d ∈ partners S D T w, ∃ t ∈ T.erase u, ({d,w,t} : Points) ∈ B := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    have p := h.result_spec ht hd hm
    obtain ⟨t,htt,he⟩ := p.form
    have hb := (mem_active.mp p.activeBlock).1
    rw [he] at hb
    refine ⟨t,mem_erase.mpr ⟨?_,htt⟩,hb⟩
    rintro rfl
    exact free_pair (h.free _ hb) (by simp) (by simp) uw
  let f := fun d => if hd : d ∈ partners S D T w then (pick d hd).choose else 0
  have hf (d) (hd : d ∈ partners S D T w) : f d ∈ T.erase u := by
    simp only [f,dif_pos hd]; exact (pick d hd).choose_spec.1
  have hf' (d) (hd : d ∈ partners S D T w) : ({d,w,f d} : Points) ∈ B := by
    simp only [f,dif_pos hd]; exact (pick d hd).choose_spec.2
  have le : (partners S D T w).card ≤ (T.erase u).card := by
    apply card_le_card_of_injOn f hf
    intro a ha b hb eq
    have ta := hf' a ha
    have tb := hf' b hb
    rw [← eq] at tb
    exact h.sys.same_third (a:=w) (b:=f a)
      (fun e => (mem_sdiff.mp (mem_singles.mp hw).1).2
        (e.symm ▸ (mem_erase.mp (hf a ha)).2)) ta tb
  rwa [card_erase_of_mem ut,h.sys.triple _ ht] at le

theorem extension_cases (ht : T ∈ active S D B) :
    (extensions S D T).card = 2 ∨ (extensions S D T).card = 3 := by
  obtain ⟨_,hi⟩ := h.extension_bounds ht
  obtain ⟨ht,d,hd⟩ := mem_active.mp ht
  have := (h.move_counts ht hd).1
  have := h.at_most_three ht hd
  by_contra! hn
  have eq : (extensions S D T).card = 4 := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (moves S D T d).card by omega)
  have hw' := (mem_moves.mp hw).1
  have sub : extensions S D T ⊆ partners S D T w := by
    intro e he
    have hs : extensions S D T ⊆ Graph.closed D S e := by
      intro a ha
      by_cases he' : a = e
      · exact mem_insert.mpr (.inl he')
      exact mem_insert_of_mem (Graph.mem_adj.mpr ⟨⟨he',(mem_extensions.mp ha).1⟩,
        h.clique ht he ha (Ne.symm he')⟩)
    have hc := eq_of_subset_of_card_le hs (by
      rw [eq,Graph.closed_size h.graph (h.cubic e (mem_extensions.mp he).1)])
    refine mem_filter.mpr ⟨he,mem_moves.mpr ⟨hw',fun edge => not_extension hw' ?_⟩⟩
    have ne : w ≠ e := fun e' => not_extension hw' (e'.symm ▸ he)
    rw [hc]
    exact mem_insert_of_mem (Graph.mem_adj.mpr
      ⟨⟨ne,(mem_sdiff.mp (mem_singles.mp hw').1).1⟩,edge⟩)
  have := (card_le_card sub).trans (h.at_most_two ht hw')
  omega

end A401266Lean.CubicModel
