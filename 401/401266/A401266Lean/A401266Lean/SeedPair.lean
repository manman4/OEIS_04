import A401266Lean.DegreeFilter

/-! Any choice of high points with total excess at least two supplies a designated pair. The heuristic order of choosing points is irrelevant. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem high_excess (g : System T H) (ht : T.card = 15) (hb : H.card = 16) :
    let D := T.filter (fun x => 4 ≤ degree H x)
    2 ≤ ∑ x ∈ D, (degree H x - 3) := by
  have bound (x : ℕ) (_ : x ∈ T) :
      degree H x ≤ 3 + (if 4 ≤ degree H x then degree H x - 3 else 0) := by
    split <;> omega
  have he := sum_le_sum bound
  rw [g.degree_sum,hb,sum_add_distrib,← sum_filter,sum_const,ht] at he
  change 16 * 3 ≤ 45 + _ at he
  dsimp only
  omega

theorem System.outside_pair (h : System V H) (hx : x ∈ T) (hp : U ∈ row H (V \ T) x) :
    U ∈ unused (restrict H (V \ T)) (V \ T) :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_row.mp hp).1,(mem_row.mp hp).2.1⟩,
    (h.row_unused (fun hy => (mem_sdiff.mp hy).2 hx) hp).2⟩

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16)
include h hv hc hs ht hq hb

theorem seed_pair {D : Family} {W : Points} (g : SevenOutside V T H D W)
    (sub : U ⊆ T) (sum : 2 ≤ ∑ x ∈ U, (degree (restrict H T) x - 3)) :
    ∃ p ∈ D, ∃ z ∈ U, p ∈ row H (V \ T) z := by
  have bound (x : ℕ) (hx : x ∈ U) :
      degree (restrict H T) x - 3 ≤ (row H (V \ T) x).card := by
    have := h.completion_degree hv hc hs ht hq hb (sub hx)
    omega
  have hd : (U : Set ℕ).PairwiseDisjoint (row H (V \ T)) :=
    fun _ ha _ _ hn => h.rows_disjoint (fun hm => (mem_sdiff.mp hm).2 (sub ha)) hn
  have b := sum.trans (sum_le_sum bound)
  rw [← card_biUnion hd] at b
  by_contra! hn
  have s : U.biUnion (row H (V \ T)) ⊆ unused (restrict H (V \ T)) (V \ T) \ D := by
    intro p hp
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hp
    exact mem_sdiff.mpr ⟨h.outside_pair (sub hx) he,fun hpd => hn p hpd x hx he⟩
  exact (by decide : ¬ 2 ≤ 1) (b.trans ((card_le_card s).trans g.spare.le))

end System

end A401266Lean
