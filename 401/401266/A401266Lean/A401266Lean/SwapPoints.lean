import A401266Lean.CubicCounts

/-! Removing the other extension points from the vertices with a single
neighbour gives exactly the possible exchanges at d. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

def moves (S : Points) (D : Family) (T : Points) (d : ℕ) :=
  (singles S D T).filter fun w => ({d,w} : Points) ∉ D

theorem mem_moves : w ∈ moves S D T d ↔ w ∈ singles S D T ∧ ({d,w} : Points) ∉ D :=
  mem_filter

theorem not_extension (hw : w ∈ singles S D T) : w ∉ extensions S D T := by
  intro he
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits D T w).card by rw [(mem_singles.mp hw).2]; decide)
  obtain ⟨hu,huw⟩ := mem_hits.mp hu
  exact free_pair (mem_extensions.mp he).2.2 (mem_insert_of_mem hu) (mem_insert_self _ _) huw

variable (h : CubicModel S D B)
include h

theorem single_or_ext (ht : T ∈ B) (hd : d ∈ extensions S D T) :
    singles S D (insert d T) ⊆ (extensions S D T).erase d ∪ moves S D T d := by
  intro w hw
  obtain ⟨ho,hc⟩ := mem_singles.mp hw
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ho
  rw [mem_insert,not_or] at hn
  obtain ⟨u,he⟩ := card_eq_one.mp hc
  have hu := mem_hits.mp (show u ∈ hits D (insert d T) w by rw [he]; simp)
  have unique : ∀ a ∈ insert d T, ({a,w} : Points) ∈ D → a = u := by
    intro a ha haw
    exact mem_singleton.mp (he ▸ mem_hits.mpr ⟨ha,haw⟩ : a ∈ ({u} : Points))
  rcases mem_insert.mp hu.1 with hdu|hut
  · subst u
    apply mem_union_left
    refine mem_erase.mpr ⟨hn.1,mem_extensions.mpr ⟨hs,hn.2,?_⟩⟩
    apply Graph.extend_free h.graph hs (h.free _ ht)
    intro a ha hwa
    have haw := (Graph.mem_adj.mp ((mem_insert.mp hwa).resolve_left
      (fun he => hn.2 (he.symm ▸ ha)))).2
    exact (mem_extensions.mp hd).2.1 (unique a (mem_insert_of_mem ha) haw ▸ ha)
  · apply mem_union_right
    refine mem_moves.mpr ⟨mem_singles.mpr ⟨mem_sdiff.mpr ⟨hs,hn.2⟩,
      card_eq_one.mpr ⟨u,?_⟩⟩,fun he => (mem_extensions.mp hd).2.1
        ((unique d (mem_insert_self _ _) he).symm ▸ hut)⟩
    exact Subset.antisymm (fun a ha => mem_singleton.mpr
      (unique a (mem_insert_of_mem (mem_hits.mp ha).1) (mem_hits.mp ha).2))
      (singleton_subset_iff.mpr (mem_hits.mpr ⟨hut,hu.2⟩))

theorem ext_singles (ht : T ∈ B) (hd : d ∈ extensions S D T) :
    (extensions S D T).erase d =
      (singles S D (insert d T)).filter (fun w => ({d,w} : Points) ∈ D) := by
  ext w
  rw [mem_filter]
  constructor
  · intro hw
    obtain ⟨hn,hw⟩ := mem_erase.mp hw
    have he := h.clique ht hd hw hn.symm
    obtain ⟨hs,ht',hf⟩ := mem_extensions.mp hw
    refine ⟨mem_singles.mpr ⟨mem_sdiff.mpr ⟨hs,by simp [hn,ht']⟩,card_eq_one.mpr ⟨d,?_⟩⟩,he⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_hits.mpr ⟨mem_insert_self _ _,he⟩))
    intro u hu
    obtain ⟨hu,huw⟩ := mem_hits.mp hu
    exact mem_singleton.mpr ((mem_insert.mp hu).resolve_right fun hu =>
      free_pair hf (mem_insert_of_mem hu) (mem_insert_self _ _) huw)
  · rintro ⟨hw,he⟩
    exact (mem_union.mp (h.single_or_ext ht hd hw)).resolve_right
      (fun hm => (mem_moves.mp hm).2 he)

theorem move_counts (ht : T ∈ B) (hd : d ∈ extensions S D T) :
    5 ≤ (extensions S D T).card + (moves S D T d).card ∧
    (singles S D (insert d T)).card + 1 ≤ (extensions S D T).card + (moves S D T d).card := by
  have he := (card_le_card (h.single_or_ext ht hd)).trans (card_union_le _ _)
  rw [card_erase_of_mem hd] at he
  have hp := card_pos.mpr (show (extensions S D T).Nonempty from ⟨d,hd⟩)
  obtain ⟨hs,hn,hf⟩ := mem_extensions.mp hd
  have hl := (h.singles_bound (insert_subset hs (h.sys.inside _ ht))
    (by rw [card_insert_of_notMem hn,h.sys.triple _ ht]) hf).1
  omega

end A401266Lean.CubicModel
