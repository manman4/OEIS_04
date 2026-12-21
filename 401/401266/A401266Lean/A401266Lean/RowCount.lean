import A401266Lean.TwentyThree

/-! The row size counts incident triples with both other points outside S.
The identity is additive to avoid truncated subtraction. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem System.row_balance (h : System V H) (hs : T ⊆ V) (hx : x ∈ T) :
    (row H (V \ T) x).card + (T.card - 1) =
      degree H x + (T.erase x \ neighbors H V x).card + degree (restrict H T) x := by
  let M := row H (V.erase x) x
  have out : row H (V \ T) x = M.filter (fun p => Disjoint p T) := by
    ext p
    simp only [M, mem_filter, mem_row]
    constructor
    · rintro ⟨hp,hc,hi⟩
      refine ⟨⟨?_,hc,hi⟩,disjoint_left.mpr (fun y hy => (mem_sdiff.mp (hp hy)).2)⟩
      intro y hy
      obtain ⟨hv,hn⟩ := mem_sdiff.mp (hp hy)
      exact mem_erase.mpr ⟨by rintro rfl; exact hn hx,hv⟩
    · rintro ⟨⟨hp,hc,hi⟩,hd⟩
      exact ⟨fun y hy => mem_sdiff.mpr ⟨(mem_erase.mp (hp hy)).2,disjoint_left.mp hd hy⟩,hc,hi⟩
  have ins : row (restrict H T) (T.erase x) x = M.filter (fun p => p ⊆ T) := by
    ext p
    simp only [M, mem_filter, mem_row, mem_restrict]
    constructor
    · rintro ⟨hp,hc,hi,_⟩
      exact ⟨⟨hp.trans (erase_subset_erase _ hs),hc,hi⟩,hp.trans (erase_subset _ _)⟩
    · rintro ⟨⟨hp,hc,hi⟩,ht⟩
      exact ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp (hp hy)).1,ht hy⟩,hc,hi,insert_subset hx ht⟩
  have hd : (M : Set Points).PairwiseDisjoint (fun p => p ∩ T) := by
    intro p hp q hq hn
    exact (h.row_matching (notMem_erase x V) hp hq hn).mono inter_subset_left inter_subset_left
  have he : M.biUnion (fun p => p ∩ T) = T.erase x ∩ neighbors H V x := by
    ext y
    constructor
    · intro hy
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hy
      obtain ⟨hm,ht⟩ := mem_inter.mp hm
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ((mem_row.mp hp).1 hm)).1,ht⟩,
        mem_biUnion.mpr ⟨p,hp,hm⟩⟩
    · intro hy
      obtain ⟨ht,hn⟩ := mem_inter.mp hy
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hn
      exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨hm,(mem_erase.mp ht).2⟩⟩
  have sums : (M.filter (fun p => Disjoint p T)).card + (T.erase x ∩ neighbors H V x).card =
      M.card + (M.filter (fun p => p ⊆ T)).card := by
    rw [← he,card_biUnion hd,card_eq_sum_ones (M.filter _),
      card_eq_sum_ones (M.filter _),card_eq_sum_ones M, sum_filter,sum_filter]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hc := (mem_row.mp hp).2.1
    by_cases ht : p ⊆ T
    · have hn : ¬ Disjoint p T := fun hq => by
        have := disjoint_iff_inter_eq_empty.mp hq
        rw [inter_eq_left.mpr ht] at this
        simp [this] at hc
      simp [hn,ht,inter_eq_left.mpr ht,hc]
    · have lt := card_lt_card (show p ∩ T ⊂ p from
        ⟨inter_subset_left,fun hq => ht (hq.trans inter_subset_right)⟩)
      by_cases hh : Disjoint p T
      · simp [hh,disjoint_iff_inter_eq_empty.mp hh,ht]
      · have nz := card_pos.mpr (show (p ∩ T).Nonempty by
          obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp hh
          exact ⟨z,mem_inter.mpr ⟨hz,hw⟩⟩)
        simp [hh,ht]
        omega
  have hc := card_sdiff_add_card_inter (T.erase x) (neighbors H V x)
  rw [card_erase_of_mem hx] at hc
  rw [out,← (h.restrictTo T).row_degree x,ins,← h.row_degree x]
  change _ = M.card + _ + _
  omega

end A401266Lean
