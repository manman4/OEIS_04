import A401266Lean.Definitions

/-! Initial values and the crossing point at five vertices. -/

namespace A401266Lean
open Finset

variable {V t u : Points} {H : Family}

theorem f_le_order (n : ℕ) : f n ≤ n := by
  obtain ⟨V, H, _, hc, he⟩ := f_attained n
  rw [← he, ← hc]
  exact alpha_le.mpr fun _ hs _ => card_le_card hs

theorem f_small {n : ℕ} (hn : n ≤ 2) : f n = n := by
  refine le_antisymm (f_le_order _) (le_f_iff.mpr ?_)
  rintro V H h rfl
  exact le_alpha (Subset.rfl) (h.small_free hn)

theorem f_three : f 3 = 2 := by
  have h : System (range 3) {range 3} := by
    constructor <;> simp
  have hu : alpha (range 3) {range 3} ≤ 2 := by
    refine alpha_le.mpr ?_
    intro s hs hf
    by_contra! hn
    have he := eq_of_subset_of_card_le hs (by simpa using hn)
    exact hf (range 3) (mem_singleton_self _) he.ge
  have he := f_le_alpha h
  rw [card_range] at he
  exact le_antisymm (he.trans hu) ((f_small (n := 2) le_rfl).ge.trans (f_mono (by decide)))

theorem System.five_blocks (h : System V H) (hv : V.card = 5)
    (ht : t ∈ H) (hu : u ∈ H) (hne : t ≠ u) :
    t ∪ u = V ∧ (t ∩ u).card = 1 ∧ ∀ b ∈ H, b = t ∨ b = u := by
  have hs := union_subset (h.inside _ ht) (h.inside _ hu)
  have hsize := card_le_card hs
  have hi := h.linear _ ht _ hu hne
  have ht3 := h.triple _ ht
  have hu3 := h.triple _ hu
  have := card_union_add_card_inter t u
  have he := eq_of_subset_of_card_le hs (by omega)
  refine ⟨he, by omega, ?_⟩
  intro b hb
  by_contra! hne'
  have hbt := h.linear _ hb _ ht hne'.1
  have hbu := h.linear _ hb _ hu hne'.2
  have hsub : b ⊆ (b ∩ t) ∪ (b ∩ u) := by
    intro x hx
    have hh := h.inside b hb hx
    rw [← he, mem_union] at hh
    simp only [mem_union, mem_inter]
    exact hh.imp (fun hy => ⟨hx,hy⟩) (fun hy => ⟨hx,hy⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := h.triple _ hb
  omega

theorem System.five_cover (h : System V H) (hv : V.card = 5) :
    ∃ x ∈ V, ∀ b ∈ H, x ∈ b := by
  by_cases hn : H.Nonempty
  · obtain ⟨t,ht⟩ := hn
    by_cases hu : ∃ u ∈ H, t ≠ u
    · obtain ⟨u,hu,he⟩ := hu
      obtain ⟨_,hi,htwo⟩ := h.five_blocks hv ht hu he
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (t ∩ u).card by omega)
      obtain ⟨hxt,hxu⟩ := mem_inter.mp hx
      refine ⟨x,h.inside _ ht hxt,?_⟩
      intro b hb
      rcases htwo b hb with rfl | rfl <;> assumption
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by rw [h.triple _ ht]; decide)
      refine ⟨x,h.inside _ ht hx,?_⟩
      intro b hb
      exact (show t = b from Classical.byContradiction fun he => hu ⟨b,hb,he⟩) ▸ hx
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
    exact ⟨x,hx,fun b hb => (hn ⟨b,hb⟩).elim⟩

theorem four_le_f_five : 4 ≤ f 5 := by
  refine le_f_iff.mpr ?_
  intro V H h hv
  obtain ⟨x,hx,hall⟩ := h.five_cover hv
  have hf : Free H (V.erase x) :=
    fun b hb hs => notMem_erase _ _ (hs (hall b hb))
  have := le_alpha (erase_subset _ _) hf
  rwa [card_erase_of_mem hx, hv] at this

theorem f_four : f 4 = 3 := by
  have : f 4 ≤ f 3 + 1 := f_step 3
  have : f 5 ≤ f 4 + 1 := f_step 4
  have := f_three
  have := four_le_f_five
  omega

theorem f_five : f 5 = 4 := by
  have : f 5 ≤ f 4 + 1 := f_step 4
  have := f_four
  have := four_le_f_five
  omega

end A401266Lean
