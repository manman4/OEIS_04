import A401266Lean.SelectedCover

/-! The tests on up to two points, a pair plus one point, and two pairs require no extra outside block. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def tested15 (D : Family) (J : Points) : Prop :=
  J.card ≤ 2 ∨ (J.card = 3 ∧ ∃ p ∈ D, p ⊆ J) ∨ ∃ p ∈ D, ∃ q ∈ D, J = p ∪ q

theorem triple_two_pairs {p q J : Points} (cp : p.card = 2) (cq : q.card = 2)
    (cj : J.card = 3) (sj : J ⊆ p ∪ q) : p ⊆ J ∨ q ⊆ J := by
  by_contra! hn
  have pc := card_lt_card (show p ∩ J ⊂ p from ⟨inter_subset_left,fun hp =>
    hn.1 (hp.trans inter_subset_right)⟩)
  have qc := card_lt_card (show q ∩ J ⊂ q from ⟨inter_subset_left,fun hq =>
    hn.2 (hq.trans inter_subset_right)⟩)
  have sub : J ⊆ (p ∩ J) ∪ (q ∩ J) := by
    rw [← union_inter_distrib_right]
    exact subset_inter sj (Subset.refl _)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

namespace SevenOutside
variable {W J I : Points} {D : Family} (g : SevenOutside V T H D W) (h : System V H)
include g h

theorem test_free (sj : J ⊆ W) (test : tested15 D J) : Free H J := by
  intro t ht sub
  have sz := h.triple _ ht
  have ss := sub.trans (sj.trans g.sub)
  have miss (p : Points) (hp : p ∈ D) : ¬ p ⊆ t := by
    obtain ⟨z,hz,he,_⟩ := g.label _ hp
    exact (h.row_unused (fun hn => (mem_sdiff.mp hn).2 hz) he).2 t (mem_restrict.mpr ⟨ht,ss⟩)
  rcases test with small|⟨c,p,hp,sp⟩|⟨p,hp,q,hq,rfl⟩
  · have := card_le_card sub
    omega
  · exact miss p hp ((eq_of_subset_of_card_le sub (by omega)).symm ▸ sp)
  · exact (triple_two_pairs (g.pairs.size _ hp) (g.pairs.size _ hq) sz sub).elim
      (miss _ hp) (miss _ hq)

theorem tests (hs : T ⊆ V) (ha : alpha V H ≤ 8) (sj : J ⊆ W)
    (test : tested15 D J) (hi : I ∈ targets T (restrict H T) (9 - J.card)) :
    covered15 (row H T) (row H (V \ T)) D J I := by
  obtain ⟨si,fi,sz⟩ := mem_targets.mp hi
  exact g.cover h hs ha sj (g.test_free h sj test) si fi (by omega)

end SevenOutside

end A401266Lean
