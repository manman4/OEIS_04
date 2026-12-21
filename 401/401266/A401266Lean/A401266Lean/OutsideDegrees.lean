import A401266Lean.TwoLowPoints

/-! The seven triples on the complement give three points of degree two and
five of degree three. The three low points form a triangle in the leave. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def TriangleProfile (S : Points) (B : Family) (D : Points) : Prop :=
  D ⊆ S ∧ D.card = 3 ∧ (S \ D).card = 5 ∧
    (∀ x ∈ D, degree B x = 2 ∧ D.erase x ⊆ missingPartners S B x) ∧
    (∀ x ∈ S \ D, degree B x = 3)

theorem System.outside_degrees (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hb : Min17 V H) (hs : T ⊆ V) (ht : T.card = 15) (hq : deficient23 V H ⊆ T)
    (he : (restrict H T).card = 16) :
    let S := V \ T
    let B := restrict H S
    B.card = 7 ∧ ∃ D, TriangleProfile S B D := by
  let S := V \ T
  let B := restrict H S
  have sz : S.card = 8 := by unfold S; rw [card_sdiff_of_subset hs,hv,ht]
  obtain ⟨eq,hr⟩ := h.inside_cycle_case hv hc hs ht hq
  have se : B.card = 7 := by unfold B S; omega
  have g : System S B := h.restrictTo S
  have deg (a : ℕ) (ha : a ∈ S) : degree B a = 2 ∨ degree B a = 3 := by
    obtain ⟨av,an⟩ := mem_sdiff.mp ha
    have small := h.min16 hv hb (insert_subset av hs) (by rw [card_insert_of_notMem an,ht])
    rw [h.count_insert an,hr a ha,he] at small
    have up := g.degree_bound ha
    change 22 ≤ 16 + (4 + degree B a) at small
    omega
  let D := S.filter fun a => degree B a = 2
  have ds : D ⊆ S := filter_subset _ _
  have lo (a : ℕ) (ha : a ∈ D) : degree B a = 2 := (mem_filter.mp ha).2
  have hi (a : ℕ) (ha : a ∈ S \ D) : degree B a = 3 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    exact (deg a ha).resolve_left (fun eq => hn (mem_filter.mpr ⟨ha,eq⟩))
  have count := sum_sdiff ds (f := degree B)
  rw [sum_const_nat hi,sum_const_nat lo,g.degree_sum,se,card_sdiff_of_subset ds,sz] at count
  have dh := card_le_card ds
  refine ⟨se,D,ds,by omega,by rw [card_sdiff_of_subset ds]; omega,?_,hi⟩
  intro a ha
  refine ⟨lo a ha,?_⟩
  intro z hz
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  exact h.low_apart hb hs ht he (ds ha) (ds hz) ne.symm
    (by rw [hr a (ds ha),lo a ha]) (by rw [hr z (ds hz),lo z hz])

end A401266Lean
