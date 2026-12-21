import A401266Lean.TenDemand

/-! Each added point gives a matching on the unused internal pairs together with a choice of one or two distinct unused partners at the roots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem ten_choice (hx : x ∈ X) (nd : x ≠ d) :
    let M := row H (base a b Y) x
    let N := row H Y x
    PairsOn Y N ∧ N ⊆ unused (restrict H Y) Y ∧
    N.card + 1 = degree (restrict H X) x + (if x = c then 1 else 0) ∧
    ∃ l ∈ Y, l ∉ N.biUnion id ∧ ({a,l} : Points) ∈ M ∧
      ((x = c ∧ M = insert {a,l} N) ∨
       (x ≠ c ∧ ∃ r ∈ Y, r ∉ N.biUnion id ∧ l ≠ r ∧ M = insert {a,l} (insert {b,r} N))) := by
  have o : Oriented V H a b c d X Y := Or.inl s
  have nx : x ∉ base a b Y := by rw [o.base_eq]; simp [hx]
  have ny : x ∉ Y := fun m => disjoint_left.mp s.dis hx m
  obtain ⟨_,db,de⟩ := s.anchor_profile h hv hc hx nd
  obtain ⟨l,hl,el⟩ := s.root_choice h hv hc hx nd
  have sub : row H Y x ⊆ row H (base a b Y) x := fun p hp => mem_row.mpr
    ⟨fun _ m => mem_insert_of_mem (mem_insert_of_mem ((mem_row.mp hp).1 m)),(mem_row.mp hp).2⟩
  have away {z u : ℕ} (hz : z ∈ ({a,b} : Points))
      (edge : ({z,u} : Points) ∈ row H (base a b Y) x) :
      ({z,u} : Points) ∉ row H Y x ∧ u ∉ (row H Y x).biUnion id := by
    have absent : ({z,u} : Points) ∉ row H Y x :=
      fun m => o.flip.root_away ((mem_row.mp m).1 (mem_insert_self _ _)) hz
    refine ⟨absent,?_⟩
    intro m
    obtain ⟨p,hp,up⟩ := mem_biUnion.mp m
    have ne : p ≠ {z,u} := fun eq => absent (eq ▸ hp)
    exact disjoint_left.mp (h.row_matching nx (sub hp) edge ne) up (by simp)
  obtain ⟨na,la⟩ := away (by simp) el
  refine ⟨h.row_pairs ny,?_,de,l,hl,la,el,?_⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_row.mp hp).1,(mem_row.mp hp).2.1⟩,
      (h.row_unused ny hp).2⟩
  have num := o.base_row h hv hc hx
  rw [s.cx] at num
  by_cases eq : x = c
  · rw [if_pos eq] at de
    refine .inl ⟨eq,(eq_of_subset_of_card_le (insert_subset el sub) ?_).symm⟩
    rw [card_insert_of_notMem na]; omega
  · rw [if_neg eq] at db de
    obtain ⟨r,hr,er⟩ := o.at_anchor (show b ∈ ({a,b} : Points) by simp) db
    obtain ⟨nb,ra⟩ := away (by simp) er
    have ne : ({a,l} : Points) ≠ {b,r} := by
      intro e
      exact o.root_edge el (insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.mpr (by rw [e]; simp)))
    have lr : l ≠ r := by
      rintro rfl
      exact disjoint_left.mp (h.row_matching nx el er ne) (show l ∈ ({a,l} : Points) by simp) (by simp)
    refine .inr ⟨eq,r,hr,ra,lr,(eq_of_subset_of_card_le (insert_subset el (insert_subset er sub)) ?_).symm⟩
    rw [card_insert_of_notMem (by simp [ne,na]),card_insert_of_notMem nb]; omega

end Sides

end A401266Lean
