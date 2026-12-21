import A401266Lean.SquareSplit

/-! The total shortfall of the outside rows is zero or one. In the latter case there are no globally unused pairs on the outside. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def shortfall (H : Family) (T : Points) (x : ℕ) := 7 - (row H T x).card

theorem System.split_rows (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16) :
    let S := V \ T
    let L := unused (restrict H S) S
    (restrict H T).card = 16 ∧ (restrict H S).card = 8 ∧ PairsOn S L ∧ L.biUnion id = S ∧
    (∑ x ∈ S, shortfall H T x) + 1 = (unused H T).card ∧
    (∑ x ∈ S, shortfall H T x) + (unused H S).card = 1 := by
  obtain ⟨A,B,ca,cb,dis,eq,l,r,e⟩ := h.square_leave hv hc
  obtain ⟨it,es,alt⟩ := h.split_sizes hv hc hs ht hq hb ca cb dis eq l r e
  have sz : (V \ T).card = 8 := by rw [card_sdiff_of_subset hs,hv,ht]
  obtain ⟨m,all⟩ := (h.restrictTo (V \ T)).eight_matching sz es
  obtain ⟨he,_,_,cap,_⟩ := h.fifteen_balance hv hc hs ht
  have tot : (∑ x ∈ V \ T, (shortfall H T x + (row H T x).card)) = (V \ T).card * 7 :=
    sum_const_nat fun x hx => Nat.sub_add_cancel (cap x hx)
  rw [sum_add_distrib,sz] at tot
  exact ⟨it,es,m,all,by omega,by omega⟩

theorem unique_shortfall {f : ℕ → ℕ} (hf : (∑ x ∈ V, f x) = 1) :
    ∃ x ∈ V, ∀ y ∈ V, y ≠ x → f y = 0 := by
  have ex : ∃ x ∈ V, f x ≠ 0 := by
    by_contra! H
    have := sum_eq_zero H
    omega
  obtain ⟨x,hx,nz⟩ := ex
  rw [← add_sum_erase _ _ hx] at hf
  have zero : (∑ y ∈ V.erase x, f y) = 0 := by omega
  exact ⟨x,hx,fun y hy ne => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero y
    (mem_erase.mpr ⟨ne,hy⟩)⟩

end A401266Lean
