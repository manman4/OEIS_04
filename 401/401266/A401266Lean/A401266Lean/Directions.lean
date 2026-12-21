import A401266Lean.Affine

/-! Count incidences of independent pairs with the thirteen parallel classes. -/

namespace A401266Lean.Affine
open Finset

def together (p : Points) (i : ℕ) : Prop :=
  ∀ x ∈ p, ∀ y ∈ p, dir i x = dir i y

open scoped Classical

theorem four_classes {p : Points} (hp : p ∈ (range 27).powersetCard 2) :
    ((range 13).filter (together p)).card = 4 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  have hx := hs (mem_insert_self _ _)
  have hy := hs (by simp : y ∈ ({x,y} : Points))
  have he : (range 13).filter (together {x,y}) =
      (range 13).filter (fun i => dir i x = dir i y) := by
    ext i
    simp only [mem_filter, together, mem_insert, mem_singleton]
    grind
  rw [he]
  exact (parallel x hx y hy hxy).1

theorem dir_lt (i x : ℕ) : dir i x < 3 := by
  unfold dir
  split_ifs <;> omega

private theorem profile : ∀ a ∈ range 5, ∀ b ∈ range 5, ∀ c ∈ range 5,
    a + b + c = 10 →
    ((a = 4 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 4) ∨
     (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 4 ∧ b = 3 ∧ c = 3) ∨
     (a = 3 ∧ b = 4 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 4)) ∧
    a.choose 2 + b.choose 2 + c.choose 2 ≤ 13 := by
  decide +kernel

theorem per_direction {S : Points} (hs : S ⊆ range 27) (hf : Free lines S)
    (h10 : S.card = 10) {i : ℕ} (hi : i ∈ range 13) :
    ((S.powersetCard 2).filter (fun p => together p i)).card ≤ 13 := by
  let part := fun c => S.filter fun x => dir i x = c
  have hpart : ∀ c ∈ range 3, (part c).card ∈ range 5 := by
    intro c hc
    have hp : part c ⊆ plane i c := fun x hx =>
      mem_filter.mpr ⟨hs (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (system.plane_bound
      (plane_complete hi c) (plane_card i hi c hc) hp (hf.subset (filter_subset _ _))))
  have hsum : ∑ c ∈ range 3, (part c).card = 10 := by
    rw [← h10]
    exact (card_eq_sum_card_fiberwise (f := dir i) (s := S) (t := range 3)
      (fun x _ => mem_range.mpr (dir_lt i x))).symm
  have hsub : (S.powersetCard 2).filter (fun p => together p i) ⊆
      (range 3).biUnion (fun c => (part c).powersetCard 2) := by
    intro p hp
    obtain ⟨hp,hpi⟩ := mem_filter.mp hp
    obtain ⟨hps,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by omega)
    exact mem_biUnion.mpr ⟨dir i x,mem_range.mpr (dir_lt i x),
      mem_powersetCard.mpr ⟨fun y hy => mem_filter.mpr ⟨hps hy,hpi y hy x hx⟩,hc⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simp only [card_powersetCard, sum_range_succ, sum_range_zero, zero_add] at hsum ⊢
  exact (profile _ (hpart 0 (by decide)) _ (hpart 1 (by decide))
    _ (hpart 2 (by decide)) hsum).2

theorem space_bound : alpha (range 27) lines ≤ 9 := by
  by_contra! hn
  obtain ⟨S,hs,hf,h10⟩ := (le_alpha_iff system).mp (show 10 ≤ alpha (range 27) lines from hn)
  have hsum :
      ∑ p ∈ S.powersetCard 2, ((range 13).filter (together p)).card =
      ∑ i ∈ range 13, ((S.powersetCard 2).filter (fun p => together p i)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have hbound : ∑ i ∈ range 13,
      ((S.powersetCard 2).filter (fun p => together p i)).card ≤ 13 * 13 := by
    refine (sum_le_sum fun i hi => per_direction hs hf h10 hi).trans ?_
    rw [sum_const_nat (m := 13) (fun _ _ => rfl), card_range]
  rw [← hsum, sum_const_nat (m := 4) (fun p hp => four_classes
    (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans hs,
      (mem_powersetCard.mp hp).2⟩)), card_powersetCard, h10] at hbound
  exact (by decide : ¬ Nat.choose 10 2 * 4 ≤ 13 * 13) hbound

theorem twenty_seven_upper : f 27 ≤ 9 := by
  simpa using (f_le_alpha system).trans space_bound

end A401266Lean.Affine
