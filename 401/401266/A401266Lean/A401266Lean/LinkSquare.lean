import A401266Lean.LinkEndpoints

/-! On 23 points the four missing pairs of a square give the two omissions after removing adjacent roots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkComponents
variable {E M N : Family} {C A W : Points} {a b c d : ℕ}

theorem single (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (ha : a ∈ deficient23 V H) (e : ({a,b} : Points) ∈ unused H V)
    (f : ({a,d} : Points) ∈ unused H V) (w : W = V \ {a,b}) (dw : d ∈ W) :
    W \ (row H W a).biUnion id = {d} := by
  have na : a ∉ W := by simp [w]
  have nb : b ∉ W := by simp [w]
  have bd : b ≠ d := fun z => nb (z.symm ▸ dw)
  have av : a ∈ V := sdiff_subset ha
  have eq : ({b,d} : Points) = missingPartners V H a := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ((h.unused_iff av).mpr e) (singleton_subset_iff.mpr ((h.unused_iff av).mpr f))
    rw [(h.low_degree hv hc ha).2,card_eq_two.mpr ⟨b,d,bd,rfl⟩]
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨dw,unmatched f W⟩))
  intro i hi
  obtain ⟨iw,no⟩ := mem_sdiff.mp hi
  have iv : i ∈ V := (show W ⊆ V by rw [w]; exact sdiff_subset) iw
  have im : i ∈ missingPartners V H a := by
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun r => na (r ▸ iw),iv⟩,?_⟩
    intro hit
    obtain ⟨p,pr,ip⟩ := mem_biUnion.mp hit
    apply no
    refine mem_biUnion.mpr ⟨p,mem_row.mpr ⟨?_,(mem_row.mp pr).2⟩,ip⟩
    intro j jp
    obtain ⟨ja,jv⟩ := mem_erase.mp ((mem_row.mp pr).1 jp)
    have jb : j ≠ b := fun r => unmatched e (V.erase a) (mem_biUnion.mpr ⟨p,pr,r ▸ jp⟩)
    simp [w,jv,ja,jb]
  rw [← eq] at im
  exact (mem_insert.mp im).resolve_left (fun r => nb (r ▸ iw))

theorem square (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (g : SquareFrame V H a b c d) (w : W = V \ {a,b}) :
    let M := row H W a
    let N := row H W b
    Disjoint M N ∧ ∃ P, Component W (M ∪ N) P ∧ c ∈ P ∧ d ∈ P ∧ P.card % 2 = 1 ∧
      gaps M P = {d} ∧ gaps N P = {c} ∧ (gaps M P ∪ gaps N P).card = 2 ∧
      ∀ C, Component W (M ∪ N) C → C ≠ P →
        C.card % 2 = 0 ∧ gaps M C = ∅ ∧ gaps N C = ∅ := by
  have sub : ({c,d} : Points) ⊆ W := by
    rw [w,← g.rest]
    exact sdiff_subset_sdiff sdiff_subset Subset.rfl
  have ne : c ≠ d := by
    have cnt := (mem_powersetCard.mp (mem_filter.mp g.opposite).1).2
    rintro rfl
    simp at cnt
  obtain ⟨m,n,dis⟩ := systems h g.edge w
  exact ⟨dis,only_path m n (single h hv hc g.left g.edge g.first w (sub (by simp)))
    (single h hv hc g.right (b := a) (by rw [pair_comm]; exact g.edge) g.second
      (by rw [pair_comm]; exact w) (sub (by simp))) ne⟩

end LinkComponents

end A401266Lean
