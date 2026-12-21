import A401266Lean.StarDegrees

/-! In the union of three matching rows, every independent four-set
contains exactly one internal block. The three rows include the centre. -/

namespace A401266Lean

open Finset

variable {V T Q W : Points} {H : Family} {x : ℕ}

theorem System.unique_in_four (h : System V H) (hw : W.card = 4)
    {t u : Points} (ht : t ∈ H) (hu : u ∈ H) (hs : t ⊆ W) (hs' : u ⊆ W) :
    t = u := by
  by_contra hn
  have he := card_union_add_card_inter t u
  have := h.linear _ ht _ hu hn
  have := card_le_card (union_subset hs hs')
  rw [h.triple _ ht,h.triple _ hu] at he
  omega

namespace StarCut

variable (h : StarCut V H x T)
include h

theorem block_free (hq : Q ⊆ insert x T) (ht : W ∈ restrict H (V \ insert x T)) :
    Free (Q.biUnion (row H (V \ insert x T))) W := by
  intro p hp
  obtain ⟨q,hm,hp⟩ := mem_biUnion.mp hp
  exact (h.bad.sys.row_unused (fun he => (mem_sdiff.mp he).2 (hq hm)) hp).2 _ ht

theorem combine (hq : Q ⊆ insert x T) (hf : Free H Q) (hw : W ⊆ V \ insert x T)
    (hg : Free (Q.biUnion (row H (V \ insert x T))) W) (hi : Free H W) :
    Free H (Q ∪ W) := by
  intro t ht hs
  obtain ⟨q,hqt,hqw⟩ := not_subset.mp (hi t ht)
  obtain ⟨y,hyt,hyq⟩ := not_subset.mp (hf t ht)
  have hq' := (mem_union.mp (hs hqt)).resolve_right hqw
  have hy' := (mem_union.mp (hs hyt)).resolve_left hyq
  have hr := h.crossing ht (hq hq') hqt (hw hy') hyt
  apply hg (t.erase q) (mem_biUnion.mpr ⟨q,hq',hr⟩)
  intro z hz
  exact (mem_union.mp (hs (mem_erase.mp hz).2)).resolve_left
    (fun hqz => (mem_sdiff.mp ((mem_row.mp hr).1 hz)).2 (hq hqz))

theorem three_free (hq : Q ⊆ insert x T) (hx : x ∈ Q) (hc : Q.card = 3) :
    Free H Q := by
  intro t ht hs
  have he := eq_of_subset_of_card_le hs (by rw [hc,h.bad.sys.triple _ ht])
  subst t
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q.erase x).card by
    rw [card_erase_of_mem hx,hc]; decide)
  obtain ⟨hn,ha'⟩ := mem_erase.mp ha
  exact (mem_filter.mp (h.spoke ((mem_insert.mp (hq ha')).resolve_left hn))).2 _ ht
    (insert_subset hx (singleton_subset_iff.mpr ha'))

theorem unique_block (hq : Q ⊆ insert x T) (hx : x ∈ Q) (hc : Q.card = 3)
    (hw : W ⊆ V \ insert x T) (hn : W.card = 4)
    (hg : Free (Q.biUnion (row H (V \ insert x T))) W) :
    ∃! t, t ∈ restrict H (V \ insert x T) ∧ t ⊆ W := by
  have nf : ¬ Free H W := by
    intro hi
    have hs := h.combine hq (h.three_free hq hx hc) hw hg hi
    have hd : Disjoint Q W := disjoint_sdiff_self_right.mono hq hw
    have hle := (le_alpha (union_subset (hq.trans h.subset) (hw.trans sdiff_subset)) hs).trans
      h.bad.small
    rw [card_union_of_disjoint hd,hc,hn] at hle
    omega
  unfold Free at nf
  push Not at nf
  obtain ⟨t,ht,hs⟩ := nf
  exact ⟨t,⟨mem_restrict.mpr ⟨ht,hs.trans hw⟩,hs⟩,fun _ hu =>
    h.bad.sys.unique_in_four hn (mem_restrict.mp hu.1).1 ht hu.2 hs⟩

end StarCut
end A401266Lean
