import A401266Lean.SelectionAverage

/-! Averaging over eight pairs forces equality for each prescribed triple of unused partners. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem three_cap (hc : U.card = 3) :
    (restrict H U).card ≤ 1 ∧ ((restrict H U).card = 1 → U ∈ H) := by
  have sub : restrict H U ⊆ {U} := by
    intro t ht
    obtain ⟨ht,le⟩ := mem_restrict.mp ht
    exact mem_singleton.mpr (eq_of_subset_of_card_le le (by rw [h.triple _ ht,hc]))
  refine ⟨(card_le_card sub).trans (card_singleton _).le,?_⟩
  intro eq
  have e := eq_of_subset_of_card_le sub (by rw [eq,card_singleton])
  exact (mem_restrict.mp (show U ∈ restrict H U by rw [e]; simp)).1

theorem twenty_equality (hv : V.card = 20) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (hu : U.card = 3) (us : U ⊆ V.erase x \ neighbors H V x) :
    H.card = 49 + degree H x ∧ (∀ u ∈ U, degree H u = 9) ∧ U ∈ H := by
  obtain ⟨M,hr,g,_⟩ := h.twenty_layout hv hx hu us
  let K := restrict H (V.erase x)
  have sys : System (V.erase x) K := h.restrictTo _
  have low := (g.average sys (k:=10) (fun S hs => by
    have e : restrict K S = restrict H S := by
      ext t
      simp only [K,mem_restrict]
      exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans hs.sub⟩,m.2⟩⟩
    rw [e]
    exact h.ten_in_eleven hv ha hx hu g hr hs)).1
  have eq := sys.weight_identity U
  rw [hu,show Nat.choose 3 2 = 3 by decide] at eq
  have count : K.card + degree H x = H.card := h.erase_count x
  have d (u : ℕ) (hm : u ∈ U) : degree K u = degree H u := by
    obtain ⟨he,ne⟩ := mem_sdiff.mp (us hm)
    have dh := h.degree_erase (mem_erase.mp he).1
    rw [if_neg ne,Nat.add_zero] at dh
    exact dh
  have cap (u : ℕ) (hm : u ∈ U) : degree K u ≤ 9 := by
    rw [d u hm]
    exact (h.twenty_partner hv (mem_erase.mp (mem_sdiff.mp (us hm)).1).2).1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by omega)
  have le := h.forty hv ha hx (us hz)
  have dz := cap _ hz
  rw [d z hz] at dz
  have sum := sum_le_sum cap
  rw [sum_const_nat (m:=9) (fun _ _ => rfl),hu] at sum
  obtain ⟨one,hit⟩ := sys.three_cap hu
  have block := hit (by omega)
  refine ⟨by omega,?_,(mem_restrict.mp block).1⟩
  intro u hm
  rw [← d u hm]
  by_contra hn
  have lt := sum_lt_sum cap ⟨u,hm,lt_of_le_of_ne (cap _ hm) hn⟩
  rw [sum_const_nat (m:=9) (fun _ _ => rfl),hu] at lt
  omega

end System

end A401266Lean
