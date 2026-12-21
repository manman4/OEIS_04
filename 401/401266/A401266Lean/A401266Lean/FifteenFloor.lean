import A401266Lean.SplitInput

/-! The fifteen-point bound uses four explicit finite nonexistence hypotheses. Summing all nine one-point extensions then gives the fourteen-point bound. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def Min15 (V : Points) (H : Family) : Prop :=
  ∀ T ⊆ V, T.card = 15 → 17 ≤ (restrict H T).card

def Min14 (V : Points) (H : Family) : Prop :=
  ∀ T ⊆ V, T.card = 14 → 11 ≤ (restrict H T).card

namespace System
variable (h : System V H) (hv : V.card = 23)
include h hv

theorem min15 (ha : alpha V H ≤ 8) (one : TestOne) (two : TestTwo)
    (three : TestThree) (four : TestFour) : Min15 V H := by
  have hb := h.min17 hv ha one two
  have hc := h.blocks83 hv ha hb
  intro T hs ht
  by_contra! hn
  have lim : (restrict H T).card ≤ 16 := by omega
  have al := (alpha_restrict_le hs).trans ha
  by_cases hq : deficient23 V H ⊆ T
  · exact three T _ (h.restrictTo T) ht al _ _ _ _ (h.cycle_data hv hc ha hb hs ht hq lim)
  · obtain ⟨W,D,g⟩ := h.split_data hv hc ha hs ht hq lim
    exact four T _ (h.restrictTo T) ht al (h.split_rows hv hc hs ht hq lim).1 W D _ _ g

theorem min14 (hb : Min15 V H) : Min14 V H := by
  intro T hs ht
  have bound (x : ℕ) (hx : x ∈ V \ T) :
      17 ≤ (restrict H T).card + (row H T x).card := by
    obtain ⟨hvx,hn⟩ := mem_sdiff.mp hx
    rw [← h.count_insert hn]
    exact hb _ (insert_subset hvx hs) (by rw [card_insert_of_notMem hn,ht])
  have sz : (V \ T).card = 9 := by rw [card_sdiff_of_subset hs,hv,ht]
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_const,sum_const,sz] at total
  change 153 ≤ 9 * (restrict H T).card + _ at total
  have count := h.pair_partition T
  rw [ht,show Nat.choose 14 2 = 91 by decide] at count
  omega

end System

end A401266Lean
