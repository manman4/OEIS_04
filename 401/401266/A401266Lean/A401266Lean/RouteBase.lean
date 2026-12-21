import A401266Lean.RouteSwaps

/-! The three base rows on the ten-point side each use both anchors. Their internal edges are an unused matching, and the two partners must be distinct and outside its support. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem route_choice (hx : x ∈ Y) :
    let M := row H (base a b X) x
    let N := row H X x
    PairsOn X N ∧ N ⊆ unused (restrict H X) X ∧ N.card = degree (restrict H Y) x ∧
      ∃ l ∈ X, ∃ r ∈ X, l ∉ N.biUnion id ∧ r ∉ N.biUnion id ∧ l ≠ r ∧
        M = insert {a,l} (insert {b,r} N) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have nx : x ∉ base a b X := by rw [o.base_eq]; simp [hx]
  have ny : x ∉ X := fun m => disjoint_left.mp s.dis m hx
  obtain ⟨da,db,de⟩ := (o.root_rows h hv hc hx).1 s.cy
  obtain ⟨l,hl,el⟩ := o.at_anchor (show a ∈ ({a,b} : Points) by simp) da
  obtain ⟨r,hr,er⟩ := o.at_anchor (show b ∈ ({a,b} : Points) by simp) db
  have sub : row H X x ⊆ row H (base a b X) x := fun p hp => mem_row.mpr
    ⟨fun _ m => mem_insert_of_mem (mem_insert_of_mem ((mem_row.mp hp).1 m)),(mem_row.mp hp).2⟩
  have away {z u : ℕ} (hz : z ∈ ({a,b} : Points))
      (edge : ({z,u} : Points) ∈ row H (base a b X) x) :
      ({z,u} : Points) ∉ row H X x ∧ u ∉ (row H X x).biUnion id := by
    have absent : ({z,u} : Points) ∉ row H X x :=
      fun m => o.flip.root_away ((mem_row.mp m).1 (mem_insert_self _ _)) hz
    refine ⟨absent,?_⟩
    intro m
    obtain ⟨p,hp,up⟩ := mem_biUnion.mp m
    have ne : p ≠ {z,u} := fun eq => absent (eq ▸ hp)
    exact disjoint_left.mp (h.row_matching nx (sub hp) edge ne) up (by simp)
  obtain ⟨na,la⟩ := away (by simp) el
  obtain ⟨nb,ra⟩ := away (by simp) er
  have ne : ({a,l} : Points) ≠ {b,r} := by
    intro e
    exact o.root_edge el (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (by rw [e]; simp)))
  have lr : l ≠ r := by
    rintro rfl
    exact disjoint_left.mp (h.row_matching nx el er ne) (show l ∈ ({a,l} : Points) by simp) (by simp)
  refine ⟨h.row_pairs ny,?_,de,l,hl,r,hr,la,ra,lr,?_⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_row.mp hp).1,(mem_row.mp hp).2.1⟩,
      (h.row_unused ny hp).2⟩
  · apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset el (insert_subset er sub))
    rw [card_insert_of_notMem (by simp [ne,na]),card_insert_of_notMem nb,
      o.base_row h hv hc hx,s.cy,de]
    omega

omit hv hc in
theorem route_cover (hd : D ∈ restrict H Y) (ax : alpha X (restrict H X) = 6) (ha : alpha V H ≤ 8) :
    let B := base a b X
    CoreCover H B D ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (row H B x) (row H B y)) ∧
      restrict H (coreSet a b X D) = insert D (restrict H X ∪ D.biUnion (fun x =>
        (row H B x).image (insert x))) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨m,sub⟩ := mem_restrict.mp hd
  have sep := o.separate sub
  refine ⟨(h.core_cover_iff m sep (o.base_alpha h ax ha).le).mp
    ((alpha_restrict_le (o.core_sub sub)).trans ha),?_,?_⟩
  · intro i hi _ _ ne
    exact h.rows_disjoint (fun b => disjoint_left.mp sep b hi) ne
  · rw [coreSet,h.rebuild_core m,o.base_blocks h]

end Sides

end A401266Lean
