import A401266Lean.LeaveCycle

/-! The unused pairs in a putative counterexample occur in disjoint
six-cycles. Counting degrees now contradicts the pair count modulo three. -/

namespace A401266Lean
open Finset

variable {H : Family} {V : Points}

theorem BadEleven.closed_count (bad : BadEleven V H) {U : Points}
    (hu : ClosedUnder V H U) : (∑ x ∈ U, degree (unused H V) x) % 12 = 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ha : ∃ a ∈ U, ∃ b, Link V H a b
    · obtain ⟨a,ha,b,hab⟩ := ha
      obtain ⟨T,ht,hn,hc,hd⟩ := bad.six_cycle hu ha hab
      have hs : ClosedUnder V H (U \ T) := by
        intro x hx y hy
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hu _ hx _ hy, fun h => hx' (hc _ h _ hy.flip)⟩
      have lt : U \ T ⊂ U := by
        apply ssubset_iff_of_subset (show U \ T ⊆ U from sdiff_subset) |>.mpr
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
        exact ⟨x,ht hx,fun h => (mem_sdiff.mp h).2 hx⟩
      have rec' := ih _ lt hs
      rw [← sum_sdiff ht, sum_const_nat hd, hn]
      omega
    · have hz : ∀ x ∈ U, degree (unused H V) x = 0 := by
        intro x hx
        rw [← Graph.adj_card (G := unused H V) (V := V) (filter_subset _ _), card_eq_zero]
        exact eq_empty_iff_forall_notMem.mpr fun y hy =>
          ha ⟨x,hx,y,(Graph.mem_adj.mp hy).2⟩
      rw [sum_eq_zero hz]
      rfl

theorem BadEleven.impossible (bad : BadEleven V H) : False := by
  have total := bad.closed_count (U := V) (fun _ _ _ h => h.flip.left)
  have hs : ∀ t ∈ unused H V, (t ∩ V).card = 2 := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    rwa [inter_eq_left.mpr ht]
  rw [degree_sum_on,sum_const_nat hs] at total
  have := (bad.sys.eleven_unused bad.size).1
  omega

theorem six_le_f_eleven : 6 ≤ f 11 := by
  apply le_f_iff.mpr
  intro V H h hv
  by_contra! hn
  obtain ⟨J,hj,_,hs,ha⟩ := h.saturate
  exact (show BadEleven V J from ⟨hj,hs,hv,by omega⟩).impossible

theorem ten_eq : f 10 = 5 := by
  have := six_le_f_eleven
  have : f 11 ≤ f 10 + 1 := f_step 10
  have := ten_upper
  omega

theorem eleven_to_fifteen {n : ℕ} (h : 11 ≤ n) (h' : n ≤ 15) : f n = 6 :=
  le_antisymm (interval_upper h') (six_le_f_eleven.trans (f_mono h))

theorem through_fifteen :
    (List.range 15).map (fun i => f (i+1)) = [1,2,2,3,4,4,4,4,4,5,6,6,6,6,6] := by
  change (List.range 9).map (fun i => f (i+1)) ++ [f 10,f 11,f 12,f 13,f 14,f 15] = _
  rw [through_nine,ten_eq,eleven_to_fifteen (n:=11) (by decide) (by decide),
    eleven_to_fifteen (n:=12) (by decide) (by decide),
    eleven_to_fifteen (n:=13) (by decide) (by decide),
    eleven_to_fifteen (n:=14) (by decide) (by decide),
    eleven_to_fifteen (n:=15) (by decide) (by decide)]
  rfl

end A401266Lean
