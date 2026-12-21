import A401266Lean.SevenAfterSwap

/-! Every eleven-point transversal in a hypothetical twenty-point system has at least ten internal blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable {M : Family} {S : Points} (h : System V H)
include h

theorem twenty_layout (hv : V.card = 20) (hx : x ∈ V) (hu : U.card = 3)
    (us : U ⊆ V.erase x \ neighbors H V x) :
    ∃ M, row H (V.erase x) x ⊆ M ∧ Layout (V.erase x) U M ∧ M.card = 8 := by
  obtain ⟨M,hr,g⟩ := h.layout us (by
    rw [card_sdiff_of_subset (us.trans sdiff_subset),card_erase_of_mem hx,hv,hu])
  have := g.pair_count
  rw [card_erase_of_mem hx,hv,hu] at this
  exact ⟨M,hr,g,by omega⟩

theorem ten_in_eleven (hv : V.card = 20) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (hu : U.card = 3) (g : Layout (V.erase x) U M)
    (hr : row H (V.erase x) x ⊆ M) (s : Picks (V.erase x) U M S) :
    10 ≤ (restrict H S).card := by
  obtain ⟨sc,sa,le⟩ := h.pick_eleven hv ha hx hu g hr s
  by_contra! hn
  obtain ⟨C,hi,pc,c⟩ := (h.restrictTo S).eleven_isolated_six sc sa (by omega)
  have eq : restrict (restrict H S) (S \ C) = restrict H (S \ C) := by
    ext t
    simp only [mem_restrict]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans sdiff_subset⟩,m.2⟩⟩
  rw [eq] at c
  obtain ⟨z,hz,y,hy,t,clean⟩ := h.exchange_clean g s hu sdiff_subset pc c
  have low := h.seven_after_swap hi pc hz (mem_sdiff.mp hy).2 clean
  have cap := h.pick_alpha hx g hr t
  omega

end System

end A401266Lean
