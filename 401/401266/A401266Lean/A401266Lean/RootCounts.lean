import A401266Lean.RootIncidence

/-! The number of row edges meeting a root is the sum of the degrees there. Each such edge uses exactly one root. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o

theorem split_row :
    (row H (base a b C) x).card = (row H C x).card +
      ∑ z ∈ ({a,b} : Points), degree (row H (base a b C) x) z := by
  let M := row H (base a b C) x
  let R := ({a,b} : Points)
  have eq : M.filter (fun p => Disjoint p R) = row H C x := by
    ext p
    simp only [M,mem_filter,mem_row]
    constructor
    · rintro ⟨⟨sp,cp,ht⟩,dis⟩
      refine ⟨fun z hz => ?_,cp,ht⟩
      have hn := disjoint_left.mp dis hz
      have hm := sp hz
      simp only [base,R,mem_insert,mem_singleton] at hn hm
      tauto
    · rintro ⟨sp,cp,ht⟩
      exact ⟨⟨fun _ hz => mem_insert_of_mem (mem_insert_of_mem (sp hz)),cp,ht⟩,
        disjoint_left.mpr (fun _ hz => o.flip.root_away (sp hz))⟩
  have val (p : Points) (hp : p ∈ M) :
      (p ∩ R).card = if ¬ Disjoint p R then 1 else 0 := by
    split
    · next nd =>
      have lt : p ∩ R ⊂ R := ⟨inter_subset_right,fun ss => o.root_edge hp (ss.trans inter_subset_left)⟩
      have le := card_lt_card lt
      have size : R.card = 2 := card_eq_two.mpr ⟨_,_,o.frame.ne,rfl⟩
      have pos : 0 < (p ∩ R).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp nd)
      omega
    · next e => rw [disjoint_iff_inter_eq_empty.mp (not_not.mp e),card_empty]
  change M.card = _ + ∑ z ∈ R, degree M z
  rw [degree_sum_on,sum_congr rfl val,← sum_filter,← card_eq_sum_ones,← eq]
  exact (card_filter_add_card_filter_not _).symm

include h
theorem incidence_count (hx : x ∈ A) :
    let R := ({a,b} : Points)
    (∑ z ∈ R, degree (row H (base a b C) x) z) + (R ∩ missingPartners V H x).card = 2 := by
  let R := ({a,b} : Points)
  have nx : x ∉ base a b C := by rw [o.base_eq]; simp [hx]
  have val (z : ℕ) (hz : z ∈ R) :
      degree (row H (base a b C) x) z = if z ∉ missingPartners V H x then 1 else 0 := by
    have ne : z ≠ x := fun e => o.root_away hx (e ▸ hz)
    simp [(h.row_pairs nx).degree_at,o.root_partner h hx hz,missingPartners,ne,o.frame.sub hz]
  have eq : R.filter (fun z => z ∉ missingPartners V H x) = R \ missingPartners V H x := by
    ext; simp
  have sz : R.card = 2 := card_eq_two.mpr ⟨_,_,o.frame.ne,rfl⟩
  change (∑ z ∈ R, _) + (R ∩ _).card = 2
  rw [sum_congr rfl val]
  rw [← sum_filter,← card_eq_sum_ones,eq,card_sdiff_add_card_inter,sz]

end Oriented

end A401266Lean
