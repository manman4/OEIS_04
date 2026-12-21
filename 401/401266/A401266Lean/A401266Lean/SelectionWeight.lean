import A401266Lean.SelectionCount

/-! Each prescribed endpoint halves the number of choices, unless its partner is already required. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S : Points} {M : Family}
namespace Layout
variable (g : Layout W U M)
include g

theorem half (xy : paired M x y) (nx : x ∉ T) (ny : y ∉ T) :
    (selections W U M (insert x T)).card * 2 = (selections W U M T).card := by
  have yx : paired M y x := ⟨xy.1.symm,by rw [pair_comm]; exact xy.2⟩
  have same := le_antisymm (g.switch xy nx) (g.switch yx ny)
  have eq : selections W U M (insert x T) ∪ selections W U M (insert y T) =
      selections W U M T := by
    ext S
    simp only [mem_union,mem_selections,insert_subset_iff]
    constructor
    · tauto
    rintro ⟨s,ts⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (({x,y} : Points) ∩ S).card by
      rw [s.one _ xy.2]; decide)
    obtain ⟨zp,zs⟩ := mem_inter.mp hz
    simp only [mem_insert,mem_singleton] at zp
    rcases zp with rfl|rfl <;> tauto
  have dis : Disjoint (selections W U M (insert x T)) (selections W U M (insert y T)) := by
    apply disjoint_left.mpr
    intro S sx sy
    obtain ⟨s,hs⟩ := mem_selections.mp sx
    exact s.free g _ xy.2 (insert_subset (hs (mem_insert_self _ _))
      (singleton_subset_iff.mpr ((mem_selections.mp sy).2 (mem_insert_self _ _))))
  rw [← eq,card_union_of_disjoint dis,same,Nat.mul_two]

theorem weight (tw : T ⊆ W) (fr : Free M T) :
    (selections W U M T).card * 2 ^ (T \ U).card = (selections W U M ∅).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T na ih =>
    have at' := insert_subset_iff.mp tw
    have step := ih at'.2 (fr.subset (subset_insert _ _))
    by_cases au : a ∈ U
    · have eq : selections W U M (insert a T) = selections W U M T := by
        ext S
        rw [mem_selections,mem_selections,insert_subset_iff]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.fixed au,h.2⟩⟩
      have de : insert a T \ U = T \ U := by
        ext z
        simp only [mem_sdiff,mem_insert]
        grind
      rw [eq,de,step]
    obtain ⟨b,_,ab⟩ := g.pairs.partner g.full (mem_sdiff.mpr ⟨at'.1,au⟩)
    have nb : b ∉ T := fun bt => fr _ ab.2 (insert_subset_insert _ (singleton_subset_iff.mpr bt))
    have de : insert a T \ U = insert a (T \ U) := by
      ext z
      simp only [mem_sdiff,mem_insert]
      grind
    rw [de,card_insert_of_notMem (fun h => na (mem_sdiff.mp h).1),pow_succ',
      ← Nat.mul_assoc,g.half ab na nb,step]

theorem triple_weight (tw : T ⊆ W) (tc : T.card = 3) :
    (selections W U M T).card * 8 ≤
      (selections W U M ∅).card * 2 ^ (T ∩ U).card := by
  by_cases fr : Free M T
  · rw [← g.weight tw fr,Nat.mul_assoc,← pow_add,card_sdiff_add_card_inter,tc]
    exact le_rfl
  have eq : selections W U M T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨s,hm⟩ := mem_selections.mp hs
    exact fr ((s.free g).subset hm)
  simp [eq]

end Layout

end A401266Lean
