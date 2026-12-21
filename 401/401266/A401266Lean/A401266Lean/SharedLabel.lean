import A401266Lean.EightMatching

/-! If the fifteen points contain the entire four-cycle and carry fifteen blocks,
the eight outside rows form four pairs with the same omitted point within each pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def omitted (H : Family) (T : Points) (x : ℕ) := T \ (row H T x).biUnion id

namespace System
variable (h : System V H)
include h

theorem one_omission (hx : x ∉ T) (ht : T.card = 15)
    (hr : (row H T x).card = 7) : (omitted H T x).card = 1 := by
  have m := h.row_pairs hx
  rw [omitted,card_sdiff_of_subset m.union_sub,m.union_card,hr,ht]

theorem shared_label {S : Points} (hd : Disjoint S T) (ht : T.card = 15)
    {z : ℕ} (hz : z ∈ T) (hp : U ∈ row H S z) (hx : x ∈ U)
    (hr : (row H T x).card = 7) : omitted H T x = {z} := by
  have nx : x ∉ T := disjoint_left.mp hd ((mem_row.mp hp).1 hx)
  have hmem : z ∈ omitted H T x := by
    apply mem_sdiff.mpr
    refine ⟨hz,?_⟩
    intro hq
    obtain ⟨q,hq,hm⟩ := mem_biUnion.mp hq
    exact h.label_not_endpoint hd hz hp hx hq hm
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem)
    (by rw [h.one_omission nx ht hr,card_singleton])).symm

omit h in
theorem complement_full (hq : deficient23 V H ⊆ T) :
    V \ T ⊆ fullPoints V H := by
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
  by_contra he
  exact hn (hq (mem_sdiff.mpr ⟨hv,he⟩))

theorem inside_cycle_case (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : deficient23 V H ⊆ T) :
    let S := V \ T
    (restrict H T).card + (restrict H S).card = 23 ∧
      ∀ x ∈ S, (row H T x).card = 4 + degree (restrict H S) x := by
  have hf := complement_full hq
  have sz : (V \ T).card = 8 := by rw [card_sdiff_of_subset hs,hv,ht]
  have eq := h.complement_count (V \ T)
  have sub : V \ (V \ T) = T := by ext; simp; grind
  rw [sub,hc,full_sum hf,h.full_pairs hv hf,card_empty,sz,show Nat.choose 8 2 = 28 by decide] at eq
  refine ⟨by omega,?_⟩
  intro x hx
  have hh := h.full_row hv sdiff_subset hx (hf hx)
  rw [sub,sz] at hh
  omega

theorem paired_rows (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : deficient23 V H ⊆ T)
    (hb : (restrict H T).card = 15) :
    let S := V \ T
    let L := unused (restrict H S) S
    (restrict H S).card = 8 ∧ PairsOn S L ∧ L.biUnion id = S ∧
    (∀ x ∈ S, degree (restrict H S) x = 3 ∧ (row H T x).card = 7) ∧
    ∀ p ∈ L, ∃ z ∈ T, p ∈ row H S z ∧ ∀ x ∈ p, omitted H T x = {z} := by
  have sz : (V \ T).card = 8 := by rw [card_sdiff_of_subset hs,hv,ht]
  obtain ⟨he,hr⟩ := h.inside_cycle_case hv hc hs ht hq
  have ec : (restrict H (V \ T)).card = 8 := by omega
  have g := h.restrictTo (V \ T)
  have reg := g.regular_eight sz ec
  obtain ⟨m,all⟩ := g.eight_matching sz ec
  have size (x : ℕ) (hx : x ∈ V \ T) : (row H T x).card = 7 := by rw [hr x hx,reg x hx]
  refine ⟨ec,m,all,fun x hx => ⟨reg x hx,size x hx⟩,?_⟩
  intro p hp
  obtain ⟨z,hz,hm⟩ := h.outside_label hp (by rw [h.full_pairs hv (complement_full hq)]; simp)
  have hz' : z ∈ T := by
    by_contra hn
    exact (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
  exact ⟨z,hz',hm,fun x hx => h.shared_label sdiff_disjoint ht hz' hm hx
    (size x (m.sub _ hp hx))⟩

end System

end A401266Lean
