import A401266Lean.ThirteenCounts

/-! Adding a fresh point preserves the blocks, increases the
independence number by one and leaves block isolation unchanged. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem pad : ∃ W : Points, System W H ∧ W.card = V.card + 1 ∧
    alpha W H = alpha V H + 1 := by
  let z := V.sup id + 1
  have hz : z ∉ V := fun hm => (Nat.not_succ_le_self _) (le_sup (f:=id) hm)
  exact ⟨insert z V,⟨fun t ht => (h.inside t ht).trans (subset_insert _ _),
    h.triple,h.linear⟩,card_insert_of_notMem hz,alpha_insert h hz⟩

theorem ten_count_six (hv : V.card = 10) (ha : alpha V H ≤ 6) : 6 ≤ H.card := by
  obtain ⟨W,hw,hn,he⟩ := h.pad
  exact hw.eleven_count (by omega) (by omega)

theorem eleven_count_six (hv : V.card = 11) (ha : alpha V H ≤ 6) : 9 ≤ H.card := by
  obtain ⟨W,hw,hn,he⟩ := h.pad
  exact hw.twelve_count (by omega) (by omega)

theorem eleven_equality_six (iso : TwelveIsolation)
    (hv : V.card = 11) (ha : alpha V H ≤ 6) (hc : H.card = 9) :
    ∃ T, Isolated H T ∧ (V \ T).card = 8 ∧ (restrict H (V \ T)).card = 8 := by
  obtain ⟨W,hw,hn,he⟩ := h.pad
  obtain ⟨T,hi⟩ := iso W H hw (by omega) (by omega) hc
  exact ⟨T,hi,by rw [card_sdiff_of_subset (h.inside _ hi.1),hv,h.triple _ hi.1],
    by rw [h.remove_isolated hi,card_erase_of_mem hi.1,hc]⟩

theorem ten_degree_three (hv : V.card = 10) (ha : alpha V H ≤ 6) (hc : H.card = 6) :
    ∃ x ∈ V, degree H x = 3 := by
  by_contra! hn
  have hd : ∀ x ∈ V, degree H x ≤ 2 := fun x hx => by
    have := h.cap_if_small hx
    have := hn x hx
    omega
  let G := intersectionGraph V H
  have ge : 8 ≤ G.card := by
    have := h.graph_lower hd
    unfold G
    omega
  have pos (T : Points) (ht : T ∈ H) : 1 ≤ Matching.deg G T := by
    by_contra! hz
    have hd' := Matching.deg_sum (graph_sub (V:=V) (H:=H))
    have he := sum_erase_add H (Matching.deg G) ht
    have le : ∀ U ∈ H.erase T, Matching.deg G U ≤ 3 :=
      fun _ hu => h.intersection_cap (mem_erase.mp hu).2
    have hb := sum_le_sum le
    rw [sum_const_nat (m:=3) (fun _ _ => rfl),card_erase_of_mem ht,hc] at hb
    change (∑ U ∈ H, Matching.deg G U) = G.card * 2 at hd'
    rw [← he] at hd'
    omega
  obtain ⟨C,hn',cc⟩ := h.perfect_cover
    (Matching.six (G:=G) graph_sub hc (by omega) (fun T ht => ⟨pos _ ht,h.intersection_cap ht⟩))
  have := h.cover_lower cc
  omega

end System

end A401266Lean
