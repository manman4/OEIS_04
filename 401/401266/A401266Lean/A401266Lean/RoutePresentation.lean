import A401266Lean.RouteSelections

/-! Compare the two order tests even when the lists of internal edges
are presented in different orders. Only the first two rows can compete
in a diagonal tie, and then each has just one internal edge. -/

namespace A401266Lean.RouteSelections
open Finset SevenRoutes CheckOrders

variable {X : Points} {p q : Pick} {t : Grid} {w k a b d : ℕ} {L R : List Points}

private theorem singleton_tail (perm : L.Perm R) (nd : L.Nodup)
    (hp : p ∈ choices X L.toFinset 1 w) : encodeRow L p = encodeRow R p := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).1
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp ((tail_length nd sub).trans sz)
  have pr := (tail_perm perm p.1).symm
  rw [hx] at pr
  simp [encodeRow,hx,List.perm_singleton.mp pr]

private theorem last_row (p : Pick) (L : List Points) :
    [(encodeRow L p).key] ≤ [(encodeRow L p).flip.key] ↔
      2 ^ p.2.1 ≤ (2:ℕ) ^ p.2.2 := by
  let x := encodeRow L p
  change [x.key] ≤ [x.flip.key] ↔ x.l ≤ x.r
  rcases lt_trichotomy x.l x.r with h|h|h
  · exact iff_of_true (le_of_lt (List.Lex.rel
      (List.Lex.rel (show 2048 + x.l < 2048 + x.r by omega)))) h.le
  · have e : x.key = x.flip.key := by simp [Code.key,Code.flip,h]
    rw [e,h]
    simp
  · have e : [x.flip.key] < [x.key] :=
      List.Lex.rel (List.Lex.rel (show 2048 + x.r < 2048 + x.l by omega))
    exact iff_of_false (not_le_of_gt e) (not_le_of_gt h)

theorem order_perm (perm : L.Perm R) (nd : L.Nodup) (ht : t ∈ grids X L k w) :
    Ordered k (table L t) ↔ Ordered k (table R t) := by
  by_cases hk : k = 4
  · subst k
    obtain ⟨hu,hvw⟩ := mem_product.mp ht
    have u := singleton_tail perm nd hu
    have v := singleton_tail perm nd (mem_product.mp hvw).1
    have last := (last_row t.2.2 L).trans (last_row t.2.2 R).symm
    have cons {x y u v : List (List ℕ)} (a b : List ℕ) (h : x ≤ y ↔ u ≤ v) :
        a :: x ≤ b :: y ↔ a :: u ≤ b :: v := by
      rcases lt_trichotomy a b with lt|rfl|gt
      · exact iff_of_true (le_of_lt (List.Lex.rel lt)) (le_of_lt (List.Lex.rel lt))
      · constructor
        · intro e
          apply List.cons_le_cons
          exact h.mp (le_of_not_gt (fun f => (not_lt_of_ge e) (List.Lex.cons f)))
        · intro e
          apply List.cons_le_cons
          exact h.mpr (le_of_not_gt (fun f => (not_lt_of_ge e) (List.Lex.cons f)))
      · exact iff_of_false (not_le_of_gt (List.Lex.rel gt)) (not_le_of_gt (List.Lex.rel gt))
    simp only [Ordered,if_pos,table,Table.key,Table.front,Table.flip,u,v]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      cons _ _ (cons _ _ last)
  · simp [Ordered,hk,table,encodeRow]

private theorem columns (sep : Disjoint (edges a b p) (edges a b q)) :
    p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2 := by
  constructor
  · intro eq
    exact disjoint_left.mp sep (mem_insert_self _ _) (by simp [edges,eq])
  · intro eq
    exact disjoint_left.mp sep (mem_insert_of_mem (mem_insert_self _ _)) (by simp [edges,eq])

theorem distinct (ht : t ∈ grids X L k w)
    (uv : Disjoint (edges a b t.1) (edges a b t.2.1))
    (vz : Disjoint (edges a b t.2.1) (edges a b t.2.2)) :
    (table L t).distinct := by
  obtain ⟨u,vz'⟩ := mem_product.mp ht
  have v := (mem_product.mp vz').1
  have inj := Nat.pow_right_injective (a := 2) (by decide)
  exact ⟨inj.ne (mem_filter.mp u).2.2.2.2,inj.ne (mem_filter.mp v).2.2.2.2,
    inj.ne (columns uv).1,inj.ne (columns uv).2,inj.ne (columns vz).1,inj.ne (columns vz).2⟩

end A401266Lean.RouteSelections
