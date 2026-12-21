import A401266Lean.ShapeSizes

/-! On the full ten-point side an internally unused pair has exactly one third point in X. This criterion uses the original ten-point side even after some points are dropped. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

theorem label_iff (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (sy : S ⊆ Y) :
    T ∈ unused (restrict H Y) S ↔ ∃ z ∈ base a b X, T ∈ row H S z := by
  have o : Oriented V H a b c d Y X := Or.inr s
  constructor
  · intro hp
    obtain ⟨pair,no⟩ := mem_filter.mp hp
    obtain ⟨sub,size⟩ := mem_powersetCard.mp pair
    have py : T ∈ unused (restrict H Y) Y := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub.trans sy,size⟩,no⟩
    obtain ⟨z,hz,m⟩ := h.outside_label py (by rw [h.full_pairs hv s.right_full]; simp)
    exact ⟨z,o.base_eq.symm ▸ hz,mem_row.mpr ⟨sub,size,(mem_row.mp m).2.2⟩⟩
  · rintro ⟨z,hz,m⟩
    rw [o.base_eq] at hz
    obtain ⟨sub,size,mt⟩ := mem_row.mp m
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,size⟩,
      (h.row_unused (mem_sdiff.mp hz).2 (mem_row.mpr ⟨sub.trans sy,size,mt⟩)).2⟩

theorem label_in_X (s : Sides V H a b c d X Y) (sy : S ⊆ Y)
    (hz : x ∈ base a b X) (m : T ∈ row H S x) : x ∈ X := by
  have p := mem_row.mpr ⟨(mem_row.mp m).1.trans (sy.trans s.right_sub),(mem_row.mp m).2⟩
  simp only [base,mem_insert] at hz
  rcases hz with rfl|rfl|hx
  · exact (s.ay _ p ((mem_row.mp m).1.trans sy)).elim
  · exact (s.byFree _ p ((mem_row.mp m).1.trans sy)).elim
  · exact hx

theorem unique_labels (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (sy : S ⊆ Y) (hp : T ∈ unused (restrict H Y) S) :
    ∃! z, z ∈ X ∧ T ∈ row H S z := by
  obtain ⟨z,hz,m⟩ := (label_iff s h hv sy).mp hp
  have zx := label_in_X s sy hz m
  refine ⟨z,⟨zx,m⟩,?_⟩
  rintro w ⟨wx,n⟩
  by_contra ne
  exact disjoint_left.mp (h.rows_disjoint (fun ww => disjoint_left.mp s.dis wx (sy ww)) ne) n m

theorem assigned (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (sy : S ⊆ Y) :
    ∃ lab : Points → ℕ, ∀ p ∈ unused (restrict H Y) S,
      lab p ∈ X ∧ p ∈ row H S (lab p) := by
  classical
  have each (p : Points) : ∃ z : ℕ, p ∈ unused (restrict H Y) S → z ∈ X ∧ p ∈ row H S z := by
    by_cases m : p ∈ unused (restrict H Y) S
    · obtain ⟨z,t,_⟩ := unique_labels s h hv sy m
      exact ⟨z,fun _ => t⟩
    · exact ⟨0,fun n => (m n).elim⟩
  choose f hf using each
  exact ⟨f,hf⟩

end LastShapes

end A401266Lean
