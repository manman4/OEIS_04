import A401266Lean.LinkHalves
import A401266Lean.Restriction

/-! Counting internal pairs on the two sides gives a bound of forty blocks off any unused pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable {A B : Points} (h : System V H)
include h

theorem internal_pair_bound (e : A ∪ B = V) (d : Disjoint A B) :
    H.card + 2 * ((restrict H A).card + (restrict H B).card) ≤
      A.card.choose 2 + B.card.choose 2 := by
  have ea : V \ A = B := by
    rw [← e]
    ext z
    rw [mem_sdiff,mem_union]
    exact ⟨fun hm => hm.1.resolve_left hm.2,fun hb =>
      ⟨Or.inr hb,fun ha => disjoint_left.mp d ha hb⟩⟩
  have eb : V \ B = A := by
    rw [← e]
    ext z
    rw [mem_sdiff,mem_union]
    exact ⟨fun hm => hm.1.resolve_right hm.2,fun ha =>
      ⟨Or.inl ha,disjoint_left.mp d ha⟩⟩
  have ca := h.complement_count A
  have cb := h.complement_count B
  rw [ea] at ca
  rw [eb] at cb
  have deg := sum_union (f:=degree H) d
  rw [e,h.degree_sum] at deg
  omega

theorem forty (hv : V.card = 20) (ha : alpha V H ≤ 7) (hx : x ∈ V)
    (hy : y ∈ V.erase x \ neighbors H V x) : H.card ≤ 40 + degree H x + degree H y := by
  obtain ⟨A,B,e,d,ca,cb,aa,ab⟩ := h.nine_sides hv ha hx hy
  have a := (h.restrictTo A).nine_count ca aa
  have b := (h.restrictTo B).nine_count cb ab
  let W := (V.erase x).erase y
  change A ∪ B = W at e
  have bound := (h.restrictTo W).internal_pair_bound e d
  have aux (S : Points) (hs : S ⊆ W) : restrict (restrict H W) S = restrict H S := by
    ext t
    simp only [mem_restrict]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans hs⟩,m.2⟩⟩
  rw [aux A (by rw [← e]; exact subset_union_left),aux B (by rw [← e]; exact subset_union_right),
    ca,cb,show Nat.choose 9 2 = 36 by decide] at bound
  obtain ⟨hy',ny⟩ := mem_sdiff.mp hy
  have eq := h.degree_erase (mem_erase.mp hy').1
  rw [if_neg ny] at eq
  have c1 := h.erase_count x
  have c2 := (h.restrictTo (V.erase x)).erase_count y
  have er : restrict (restrict H (V.erase x)) W = restrict H W := by
    ext t
    simp only [mem_restrict]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans (erase_subset _ _)⟩,m.2⟩⟩
  change (restrict (restrict H (V.erase x)) W).card + _ = _ at c2
  rw [er] at c2
  omega

theorem twenty_partner (hv : V.card = 20) (hx : x ∈ V) :
    degree H x ≤ 9 ∧ (V.erase x \ neighbors H V x).Nonempty := by
  have := h.degree_bound hx
  refine ⟨by omega,card_pos.mp ?_⟩
  rw [h.unused_degree hx]
  omega

theorem twenty_cap (hv : V.card = 20) (ha : alpha V H ≤ 7) : H.card ≤ 58 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨dx,y,hy⟩ := h.twenty_partner hv hx
  have dy := (h.twenty_partner hv (mem_erase.mp (mem_sdiff.mp hy).1).2).1
  have := h.forty hv ha hx hy
  omega

theorem twenty_low (hv : V.card = 20) (ha : alpha V H ≤ 7) :
    ∃ x ∈ V, degree H x ≤ 8 := by
  by_contra! hn
  have le := sum_le_sum (s:=V) (f:=fun _ => 9) (g:=degree H) (fun x hx => hn x hx)
  rw [sum_const_nat (m:=9) (fun _ _ => rfl),h.degree_sum,hv] at le
  have := h.twenty_cap hv ha
  omega

end System

end A401266Lean
