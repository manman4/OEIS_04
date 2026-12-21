import A401266Lean.Eleven

/-! Maximal matchings on each side of the residual cut. -/

namespace A401266Lean
open Finset

variable {H : Family} {V W Q A B : Points} {x y : ℕ}

theorem side_pairs (hc : residual H Q W = Graph.cross A B) (ha : A ⊆ W)
    (hd : Disjoint A B) : A.powersetCard 2 ⊆ Q.biUnion (row H A) := by
  intro p hp
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hp
  have hm : p ∈ Q.biUnion (row H W) := by
    by_contra hn
    have hr : p ∈ residual H Q W :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hs.trans ha,h2⟩,hn⟩
    rw [hc] at hr
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mp hd (hs (by simp : v ∈ ({u,v} : Points))) (mem_product.mp h).2
  obtain ⟨z,hz,hp'⟩ := mem_biUnion.mp hm
  exact mem_biUnion.mpr ⟨_,hz,mem_row.mpr ⟨hs,h2,(mem_row.mp hp').2.2⟩⟩

theorem System.side_size (h : System V H) (hq : Q.card = 3)
    (hd : Disjoint Q A) (ha : A.card = 3 ∨ A.card = 4)
    (hp : A.powersetCard 2 ⊆ Q.biUnion (row H A)) (hx : x ∈ Q) :
    (row H A x).card = A.card / 2 := by
  have bound : ∀ z ∈ Q, (row H A z).card ≤ A.card / 2 := by
    intro z hz
    have hh := h.row_size (S := A) (disjoint_left.mp hd hz)
    omega
  have he := (card_le_card hp).trans card_biUnion_le
  rw [card_powersetCard] at he
  have ht : A.card.choose 2 = ∑ _ ∈ Q, A.card / 2 := by
    rw [sum_const,hq]
    rcases ha with ha|ha <;> rw [ha] <;> decide
  apply le_antisymm (bound _ hx)
  by_contra! hn
  have hlt := sum_lt_sum bound ⟨x,hx,hn⟩
  rw [ht] at he
  exact (not_lt_of_ge he) hlt

theorem System.side_covered (h : System V H) (hx : x ∉ B)
    (hb : B.card = 4) (hr : (row H B x).card = 2) :
    (row H B x).biUnion id = B := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    exact (mem_row.mp hp).1 hz
  · rw [card_biUnion (h.row_matching hx),
      sum_const_nat (s := row H B x) (f := fun p => (id p).card)
        (fun p hp => (mem_row.mp hp).2.1),hr,hb]

theorem unused_misses {p : Points} (hy : ({x,y} : Points) ∈ unused H V)
    (hp : p ∈ row H A x) : y ∉ p := by
  intro h
  exact (mem_filter.mp hy).2 _ (mem_row.mp hp).2.2
    (insert_subset_insert _ (singleton_subset_iff.mpr h))

theorem System.hole (h : System V H) (hq : Q.card = 3) (hd : Disjoint Q W)
    (hc : residual H Q W = Graph.cross A B) (hu : A ∪ B = W)
    (hab : Disjoint A B) (hb : B.card = 4) (hx : x ∈ Q)
    (hy : y ∈ W) (he : ({x,y} : Points) ∈ unused H V) : y ∈ A := by
  have hs : B ⊆ W := by rw [← hu]; exact subset_union_right
  have hp := side_pairs (hc.trans (Graph.cross_flip _ _)) hs hab.symm
  have hm := h.side_size hq (hd.mono_right hs) (Or.inr hb) hp hx
  rw [hb] at hm
  rw [← hu] at hy
  refine (mem_union.mp hy).resolve_right ?_
  intro hby
  have heq := h.side_covered (disjoint_left.mp (hd.mono_right hs) hx) hb hm
  rw [← heq] at hby
  obtain ⟨p,hp',hy'⟩ := mem_biUnion.mp hby
  exact unused_misses he hp' hy'

end A401266Lean
