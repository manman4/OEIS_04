import A401266Lean.EightyThree

/-! The unused graph is a complete bipartite graph with two vertices on each
side, together with isolated vertices. Its bipartition is obtained by
choosing one deficient point and taking its two unused partners. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def SquareLeave (V : Points) (H : Family) : Prop :=
  ∃ A B : Points, A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ A ∪ B = deficient23 V H ∧
    (∀ x ∈ A, missingPartners V H x = B) ∧
    (∀ x ∈ B, missingPartners V H x = A) ∧
    (∀ x ∈ fullPoints V H, missingPartners V H x = ∅)

namespace System
variable (h : System V H)
include h

theorem missing_symm (hx : x ∈ V) (hy : y ∈ V) :
    y ∈ missingPartners V H x ↔ x ∈ missingPartners V H y := by
  unfold missingPartners
  rw [h.unused_iff hx,h.unused_iff hy,pair_comm]

theorem square_leave (hv : V.card = 23) (hc : H.card = 83) : SquareLeave V H := by
  let Q := deficient23 V H
  have qv : Q ⊆ V := sdiff_subset
  have hq : Q.card = 4 := h.four_low hv hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
  let B := missingPartners V H x
  let A := Q \ B
  have bq : B ⊆ Q := (h.hole_support hv (qv hx)).trans (erase_subset _ _)
  have cb : B.card = 2 := (h.low_degree hv hc hx).2
  have ca : A.card = 2 := by rw [show A = Q \ B from rfl,card_sdiff_of_subset bq,hq,cb]
  have ax : x ∈ A := mem_sdiff.mpr ⟨hx,fun hz =>
    (mem_erase.mp ((h.hole_support hv (qv hx)) hz)).1 rfl⟩
  have allA (a : ℕ) (ha : a ∈ A) : missingPartners V H a = B := by
    by_cases ex : a = x
    · subst a; rfl
    have aq := (mem_sdiff.mp ha).1
    have eq : A = {x,a} := (eq_of_subset_of_card_le
      (insert_subset ax (singleton_subset_iff.mpr ha))
      (by rw [ca,show ({x,a} : Points).card = 2 from card_eq_two.mpr ⟨x,a,Ne.symm ex,rfl⟩])).symm
    refine eq_of_subset_of_card_le ?_ (by rw [(h.low_degree hv hc aq).2,cb])
    intro y hy
    obtain ⟨hne,hyq⟩ := mem_erase.mp (h.hole_support hv (qv aq) hy)
    by_contra hn
    have hya : y ∈ A := mem_sdiff.mpr ⟨hyq,hn⟩
    rw [eq,mem_insert,mem_singleton] at hya
    have ey := hya.resolve_right hne
    subst y
    exact (mem_sdiff.mp ha).2 ((h.missing_symm (qv aq) (qv hx)).mp hy)
  refine ⟨A,B,ca,cb,sdiff_disjoint,sdiff_union_of_subset bq,allA,?_,?_⟩
  · intro b hb
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [(h.low_degree hv hc (bq hb)).2,ca])
    intro a ha
    rw [h.missing_symm (qv (bq hb)) (qv (mem_sdiff.mp ha).1),allA a ha]
    exact hb
  · intro a ha
    obtain ⟨hav,hd⟩ := mem_filter.mp ha
    exact card_eq_zero.mp (by unfold missingPartners; rw [h.unused_degree hav,hv,hd])

theorem reduce_to_square (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (one : TestOne) (two : TestTwo) :
    H.card = 83 ∧ SquareLeave V H ∧
      (∀ x ∈ deficient23 V H, degree H x = 10) ∧
      (∀ x ∈ V \ deficient23 V H, degree H x = 11) := by
  have hc := h.blocks83 hv ha (h.min17 hv ha one two)
  refine ⟨hc,h.square_leave hv hc,fun x hx => (h.low_degree hv hc hx).1,?_⟩
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hf : x ∈ fullPoints V H := by by_contra hh; exact hn (mem_sdiff.mpr ⟨hx,hh⟩)
  exact (mem_filter.mp hf).2

end System

end A401266Lean
