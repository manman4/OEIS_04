import A401266Lean.Sixteen

/-! The cut between a star component and the twelve remaining points. -/

namespace A401266Lean
open Finset

structure StarCut (V : Points) (H : Family) (x : ℕ) (T : Points) : Prop where
  bad : BadSixteen V H
  center : x ∈ V
  block : T ∈ H
  adj : Graph.adj (unused H V) V x = T
  leaves : ∀ a ∈ T, Graph.adj (unused H V) V a = {x}

variable {V T t : Points} {H : Family} {x y q z : ℕ}

theorem BadSixteen.cut (bad : BadSixteen V H) : ∃ x T, StarCut V H x T := by
  obtain ⟨x,hx,T,ht,ha,hl⟩ := bad.star
  exact ⟨x,T,bad,hx,ht,ha,hl⟩

namespace StarCut

variable (h : StarCut V H x T)
include h

theorem spoke (ha : q ∈ T) : Link V H x q :=
  (Graph.mem_adj.mp (show q ∈ Graph.adj (unused H V) V x by rwa [h.adj])).2

theorem outside : x ∉ T := fun hx => (h.spoke hx).ne rfl

theorem subset : insert x T ⊆ V :=
  insert_subset h.center (h.bad.sys.inside _ h.block)

theorem size : (insert x T).card = 4 := by
  rw [card_insert_of_notMem h.outside,h.bad.sys.triple _ h.block]

theorem twelve : (V \ insert x T).card = 12 := by
  rw [card_sdiff_of_subset h.subset,h.bad.size,h.size]

theorem cross_pair (hq : q ∈ insert x T) (hy : y ∈ V \ insert x T) :
    ∃ t ∈ H, q ∈ t ∧ y ∈ t := by
  obtain ⟨hyv,hyn⟩ := mem_sdiff.mp hy
  have hn : q ≠ y := fun he => hyn (he ▸ hq)
  by_contra! hf
  have hp : Link V H q y := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (h.subset hq)
      (singleton_subset_iff.mpr hyv), card_eq_two.mpr ⟨_,_,hn,rfl⟩⟩,?_⟩
    intro p hp hs
    exact hf p hp (hs (by simp)) (hs (by simp))
  have ha := hp.adj
  apply hyn
  rcases mem_insert.mp hq with rfl|ht
  · rw [h.adj] at ha
    exact mem_insert_of_mem ha
  · rw [h.leaves _ ht] at ha
    exact mem_insert.mpr (.inl (mem_singleton.mp ha))

theorem crossing (ht : t ∈ H) (hq : q ∈ insert x T) (hqt : q ∈ t)
    (hy : y ∈ V \ insert x T) (hyt : y ∈ t) :
    t.erase q ∈ row H (V \ insert x T) q := by
  refine mem_row.mpr ⟨?_,by rw [card_erase_of_mem hqt,h.bad.sys.triple _ ht],
    by rwa [insert_erase hqt]⟩
  intro z hz
  obtain ⟨hn,hzt⟩ := mem_erase.mp hz
  refine mem_sdiff.mpr ⟨h.bad.sys.inside _ ht hzt,?_⟩
  intro hz'
  have hs : ({q,z} : Points) ⊆ t := insert_subset hqt (singleton_subset_iff.mpr hzt)
  rcases mem_insert.mp hq with hqx|hq'
  · subst q
    exact (mem_filter.mp (h.spoke ((mem_insert.mp hz').resolve_left hn))).2 _ ht hs
  rcases mem_insert.mp hz' with hzx|hz''
  · subst z
    exact (mem_filter.mp (h.spoke hq').flip).2 _ ht hs
  have he := linear_iff_unique_pair.mp h.bad.sys.linear _ (card_eq_two.mpr
    ⟨_,_,hn.symm,rfl⟩) _ ht _ h.block hs (insert_subset hq' (singleton_subset_iff.mpr hz''))
  exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (he ▸ hyt : y ∈ T))

theorem perfect (hq : q ∈ insert x T) (hy : y ∈ V \ insert x T) :
    degree (row H (V \ insert x T) q) y = 1 := by
  obtain ⟨t,ht,hqt,hyt⟩ := h.cross_pair hq hy
  have hp := h.crossing ht hq hqt hy hyt
  have hyp : y ∈ t.erase q := mem_erase.mpr
    ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hq),hyt⟩
  apply card_eq_one.mpr
  refine ⟨t.erase q,?_⟩
  ext p
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hm,hy'⟩
    by_contra hn
    exact disjoint_left.mp (h.bad.sys.row_matching
      (show q ∉ V \ insert x T from fun hq' => (mem_sdiff.mp hq').2 hq) hm hp hn) hy' hyp
  · rintro rfl
    exact ⟨hp,hyp⟩

end StarCut
end A401266Lean
