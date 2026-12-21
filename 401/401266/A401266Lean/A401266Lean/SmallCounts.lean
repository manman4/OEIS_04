import A401266Lean.BlockCover
import A401266Lean.MatchingTwo

/-! Bounds for orders eleven and twelve using the intersection graph.
Two disjoint block pairs save two points in a cover. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem matching_saving {M : Finset Family} (hm : M ⊆ intersectionGraph V H)
    (hd : (M : Set Family).PairwiseDisjoint id) :
    V.card + M.card ≤ alpha V H + H.card := by
  obtain ⟨C,hc,hcov⟩ := h.matching_points hm
  let L := M.biUnion id
  have sub : L ⊆ H := by
    intro t ht
    obtain ⟨P,hp,ht⟩ := mem_biUnion.mp ht
    exact (mem_powersetCard.mp (graph_sub (hm hp))).1 ht
  have hl : L.card = M.card * 2 := by
    unfold L
    rw [card_biUnion hd]
    exact sum_const_nat fun P hp => (mem_powersetCard.mp (graph_sub (hm hp))).2
  have hh : System V (H \ L) :=
    ⟨fun _ ht => h.inside _ (mem_sdiff.mp ht).1,fun _ ht => h.triple _ (mem_sdiff.mp ht).1,
      fun _ ht _ hu => h.linear _ (mem_sdiff.mp ht).1 _ (mem_sdiff.mp hu).1⟩
  obtain ⟨K,hk,hkc⟩ := hh.choose_cover
  have comb : Covers H (C ∪ K) := by
    intro t ht
    by_cases hs : t ∈ L
    · obtain ⟨x,hx,hxc⟩ := hcov t hs
      exact ⟨x,hx,mem_union_left _ hxc⟩
    · obtain ⟨x,hx,hxk⟩ := hkc t (mem_sdiff.mpr ⟨ht,hs⟩)
      exact ⟨x,hx,mem_union_right _ hxk⟩
  rw [card_sdiff_of_subset sub] at hk
  have := h.cover_lower comb
  have := card_union_le C K
  have := card_le_card sub
  omega

theorem eleven_count (hv : V.card = 11) (ha : alpha V H ≤ 7) : 6 ≤ H.card := by
  by_contra! hc
  have hd : ∀ x ∈ V, degree H x ≤ 2 := by
    intro x hx
    have := h.cap_if_small hx
    omega
  have eq : H.card = 5 := by
    by_contra hn
    have cap : ∀ x ∈ V, degree H x ≤ 1 := fun x hx => by
      have := h.cap_if_small hx
      omega
    have le := sum_le_sum cap
    rw [h.degree_sum,← card_eq_sum_ones] at le
    have := h.count_cover
    omega
  have := h.graph_lower hd
  obtain ⟨p,hp,q,hq,dis⟩ := Matching.two_disjoint (graph_sub (V:=V) (H:=H))
    (by omega) (fun _ ht => h.intersection_cap ht)
  have ne : p ≠ q := by
    rintro rfl
    have h2 := (mem_powersetCard.mp (graph_sub hp)).2
    rw [disjoint_self.mp dis] at h2
    simp at h2
  have sub : ({p,q} : Finset Family) ⊆ intersectionGraph V H :=
    insert_subset hp (singleton_subset_iff.mpr hq)
  have dh : (({p,q} : Finset Family) : Set Family).PairwiseDisjoint id := by
    intro a hab b hbb hn
    have h1 : a = p ∨ a = q := by simpa using hab
    have h2 : b = p ∨ b = q := by simpa using hbb
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
      first | exact (hn rfl).elim | exact dis | exact dis.symm
  have he := h.matching_saving sub dh
  rw [card_eq_two.mpr ⟨_,_,ne,rfl⟩] at he
  omega

theorem cover_of_alpha {k : ℕ} (hk : V.card ≤ alpha V H + k) :
    ∃ C ⊆ V, C.card ≤ k ∧ Covers H C := by
  obtain ⟨s,hs,hf,hc⟩ := alpha_attained h
  refine ⟨V \ s,sdiff_subset,by rw [card_sdiff_of_subset hs,hc]; omega,?_⟩
  apply (h.cover_iff _).mpr
  apply hf.subset
  intro a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact by by_contra hm; exact hn (mem_sdiff.mpr ⟨ha,hm⟩)

theorem eleven_cover (hv : V.card = 11) (hc : H.card ≤ 5) :
    ∃ C ⊆ V, C.card ≤ 3 ∧ Covers H C := by
  apply h.cover_of_alpha
  by_contra! hn
  have := h.eleven_count hv (by omega)
  omega

end System

end A401266Lean
