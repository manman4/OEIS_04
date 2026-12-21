import A401266Lean.SmallTotals
import A401266Lean.RowCount

/-! A full point used in a seven-point set has five plus its internal degree
many pairs on the complement. Equality in the 16-point lower bound is impossible. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23)
include h hv

theorem full_row (hs : T ⊆ V) (hx : x ∈ T) (hf : x ∈ fullPoints V H) :
    (row H (V \ T) x).card + (T.card - 1) = 11 + degree (restrict H T) x := by
  have he : T.erase x \ neighbors H V x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hm
    exact hn ((h.neighbor_iff hne).mpr (h.full_used hv hf (hs hy) hne))
  have hb := h.row_balance hs hx
  rwa [(mem_filter.mp hf).2,he,card_empty,Nat.add_zero] at hb

theorem full_seven (hb : Min17 V H) (hc : H.card ≤ 82)
    (hs : T ⊆ fullPoints V H) (ht : T.card = 7) :
    (restrict H T).card + 79 ≤ H.card := by
  have sub := full_sub hs
  have sz : (V \ T).card = 16 := by rw [card_sdiff_of_subset sub,hv,ht]
  have lo := h.min16 hv hb sdiff_subset sz
  have he := h.complement_count T
  rw [h.full_pairs hv hs,card_empty,full_sum hs,ht,show Nat.choose 7 2 = 21 by decide] at he
  by_contra! bad
  have heq : (restrict H (V \ T)).card = 22 := by omega
  have lb (x : ℕ) (hx : x ∈ T) : 2 ≤ degree (restrict H T) x := by
    have hx' : x ∈ V \ (V \ T) :=
      mem_sdiff.mpr ⟨sub hx,fun hx' => (mem_sdiff.mp hx').2 hx⟩
    have := h.sharp_extension hb sdiff_subset sz hx' heq.le
    have := h.full_row hv sub hx (hs hx)
    omega
  have tot := sum_le_sum lb
  rw [sum_const_nat (m := 2) (fun _ _ => rfl),ht,(h.restrictTo T).degree_sum] at tot
  omega

theorem small_full_set (hb : Min17 V H) (hc : H.card ≤ 82)
    (hs : T ⊆ fullPoints V H) (ht : T.card ≤ 7) :
    (restrict H T).card + 79 ≤ H.card := by
  have low := (h.range23 hv (fun S hS he => (hb S hS he).1)).1
  have many := h.full_count hv
  obtain ⟨U,hu,hp,he⟩ := exists_subsuperset_card_eq hs ht (by omega)
  have := h.full_seven hv hb hc hp he
  have := card_le_card (restrict_mono H hu)
  omega

end System

end A401266Lean
