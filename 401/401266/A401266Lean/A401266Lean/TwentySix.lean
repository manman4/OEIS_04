import A401266Lean.SwapDegrees

/-! The lower bound at order twenty-six does not use the enumeration at order twenty-three. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem System.twenty_six_impossible (h : System V H) (hv : V.card = 26)
    (ha : alpha V H ≤ 8) : False := by
  obtain ⟨a,hv',hmax⟩ := exists_max_image V (degree H) (card_pos.mp (by omega))
  have da := (h.twenty_six_bound hv).2 _ hv'
  have pos : 0 < (V.erase a \ neighbors H V a).card := by
    rw [h.unused_degree hv',hv]
    omega
  obtain ⟨b,hb⟩ := card_pos.mp pos
  have sub := singleton_subset_iff.mpr hb
  obtain ⟨M,hr,g⟩ := h.layout sub (by
    rw [card_sdiff_of_subset (sub.trans sdiff_subset),card_erase_of_mem hv',hv,card_singleton])
  obtain ⟨_,_,_,eq⟩ := h.full_twenty_six hv ha hv' hmax hb g hr
  obtain ⟨S,s,db⟩ := h.zero_selection g
  obtain ⟨sc,sa,_⟩ := h.pick_thirteen hv ha hv' g hr s
  have bs := s.fixed (mem_singleton_self _)
  obtain ⟨D,P,core⟩ := h.nine_core sc sa (eq S s) bs db
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by rw [core.nine]; decide)
  obtain ⟨zs,_,zb⟩ := core.parts hz
  obtain ⟨w,hw,_,t⟩ := s.exchange g (mem_sdiff.mpr ⟨zs,fun e => zb (mem_singleton.mp e)⟩)
  exact core.impossible_swap h hz (mem_sdiff.mp hw).2 (eq _ t) (h.pick_thirteen hv ha hv' g hr t).2.1

theorem nine_le_f_twenty_six : 9 ≤ f 26 := by
  apply le_f_iff.mpr
  intro V H h hv
  by_contra! hn
  exact h.twenty_six_impossible hv (by omega)

theorem twenty_six_to_twenty_seven {n : ℕ} (hl : 26 ≤ n) (hu : n ≤ 27) : f n = 9 :=
  le_antisymm (through_twenty_seven hu) (nine_le_f_twenty_six.trans (f_mono hl))

theorem twenty_six_and_twenty_seven : f 26 = 9 ∧ f 27 = 9 :=
  ⟨twenty_six_to_twenty_seven (by decide) (by decide),
    twenty_six_to_twenty_seven (by decide) (by decide)⟩

end A401266Lean
