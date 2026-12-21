import A401266Lean.StarCut

/-! Counting the four crossing blocks through each remaining point. -/
namespace A401266Lean.StarCut
open Finset

variable {V T Q : Points} {H : Family} {x y : ℕ}
variable (h : StarCut V H x T)
include h

theorem cross_degree (hy : y ∈ V \ insert x T) :
    degree (restrict H (V \ insert x T)) y + 4 = degree H y := by
  let U := insert x T
  let A := H.filter fun t => y ∈ t
  let B := (restrict H (V \ U)).filter fun t => y ∈ t
  have sub : B ⊆ A := by
    intro t ht
    obtain ⟨hr,hy'⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_restrict.mp hr).1,hy'⟩
  have one : ∀ q ∈ U, degree (A \ B) q = 1 := by
    intro q hq
    obtain ⟨t,ht,hqt,hyt⟩ := h.cross_pair hq hy
    have hn : q ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ hq)
    apply card_eq_one.mpr
    refine ⟨t,?_⟩
    ext p
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hp,hqp⟩
      obtain ⟨hp',hyp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
      exact linear_iff_unique_pair.mp h.bad.sys.linear _
        (card_eq_two.mpr ⟨_,_,hn,rfl⟩) _ hp' _ ht
        (insert_subset hqp (singleton_subset_iff.mpr hyp))
        (insert_subset hqt (singleton_subset_iff.mpr hyt))
    · rintro rfl
      refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hyt⟩,?_⟩,hqt⟩
      intro hb
      exact (mem_sdiff.mp ((mem_restrict.mp (mem_filter.mp hb).1).2 hqt)).2 hq
  have single : ∀ t ∈ A \ B, (t ∩ U).card = 1 := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
    obtain ⟨ht',hyt⟩ := mem_filter.mp ha
    have hex : ∃ q ∈ t, q ∈ U := by
      by_contra! hn
      exact hb (mem_filter.mpr ⟨mem_restrict.mpr ⟨ht',fun z hz =>
        mem_sdiff.mpr ⟨h.bad.sys.inside _ ht' hz,hn z hz⟩⟩,hyt⟩)
    obtain ⟨q,hqt,hq⟩ := hex
    have hs := (mem_row.mp (h.crossing ht' hq hqt hy hyt)).1
    apply card_eq_one.mpr
    refine ⟨q,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqt,hq⟩))⟩
    intro z hz
    obtain ⟨hzt,hzu⟩ := mem_inter.mp hz
    exact mem_singleton.mpr (by
      by_contra hn
      exact (mem_sdiff.mp (hs (mem_erase.mpr ⟨hn,hzt⟩))).2 hzu)
  have hc := degree_sum_on (A \ B) U
  rw [sum_const_nat one,sum_const_nat single,card_sdiff_of_subset sub] at hc
  have hu : U.card = 4 := h.size
  change B.card + 4 = A.card
  omega

theorem inside_degree (hy : y ∈ V \ insert x T) :
    degree (restrict H (V \ insert x T)) y = 2 ∨
    degree (restrict H (V \ insert x T)) y = 3 := by
  have hv := (mem_sdiff.mp hy).1
  have hd := h.bad.degree_cases hv
  rw [h.bad.sys.leave_adj hv,h.bad.sys.unused_degree hv,h.bad.size] at hd
  have := h.cross_degree hy
  omega

theorem row_family (hq : Q ⊆ insert x T) :
    (Q : Set ℕ).PairwiseDisjoint (row H (V \ insert x T)) := by
  intro a ha b _ hn
  exact h.bad.sys.rows_disjoint (fun he => (mem_sdiff.mp he).2 (hq ha)) hn

theorem regular (hq : Q ⊆ insert x T) (hy : y ∈ V \ insert x T) :
    degree (Q.biUnion (row H (V \ insert x T))) y = Q.card := by
  let R := row H (V \ insert x T)
  let F := fun q => (R q).filter fun p => y ∈ p
  have hd : (Q : Set ℕ).PairwiseDisjoint F := by
    intro a ha b hb hn
    exact (h.row_family hq ha hb hn).mono (filter_subset _ _) (filter_subset _ _)
  have he : (Q.biUnion R).filter (fun p => y ∈ p) = Q.biUnion F := by
    ext p
    simp only [F,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨q,hq',hp⟩,hy'⟩
      exact ⟨q,hq',hp,hy'⟩
    · rintro ⟨q,hq',hp,hy'⟩
      exact ⟨⟨q,hq',hp⟩,hy'⟩
  change ((Q.biUnion R).filter (fun p => y ∈ p)).card = Q.card
  rw [he,card_biUnion hd,sum_const_nat (f:=fun q => (F q).card) (m:=1) (fun q hm => h.perfect (hq hm) hy),Nat.mul_one]

end A401266Lean.StarCut
