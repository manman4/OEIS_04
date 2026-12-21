import A401266Lean.ShapeOrder

/-! Rows on the retained vertices are distinct. Any injective numbering of their options permits the strict orders used for the initial and extra vertices. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

theorem Layout.ranks (m : Layout Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (rank : ℕ → ℕ)
    (dist : ∀ i ∈ D ∪ E, ∀ j ∈ D ∪ E, rank i = rank j →
      row H (base a b X) i = row H (base a b X) j) :
    Set.InjOn rank (D ∪ E : Points) := by
  have o : Oriented V H a b c d Y X := Or.inr s
  intro i hi j hj eq
  by_contra ne
  have ni : i ∉ base a b X := by
    rw [o.base_eq]
    exact fun z => (mem_sdiff.mp z).2 (m.1.1 (mem_insert_of_mem hi))
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (row H (base a b X) i).card by
    rw [(m.rows s h hv hc).1 i hi]; decide)
  exact disjoint_left.mp (h.rows_disjoint ni ne) hp (dist i hi j hj eq ▸ hp)

theorem Pattern.orders (m : Pattern Y G D E w L) (r : ℕ → ℕ)
    (inj : Set.InjOn r (D ∪ E : Points)) :
    (∃ i j k, D = {i,j,k} ∧ r i < r j ∧ r j < r k) ∧
    ((∃ i j, E = {i,j} ∧ r i < r j) ∨
      (∃ i j k, E = {i,j,k} ∧ r i < r j ∧ r j < r k)) := by
  have ie : Set.InjOn r E := inj.mono (show E ⊆ D ∪ E from subset_union_right)
  refine ⟨order_three m.2.1 r (inj.mono (show D ⊆ D ∪ E from subset_union_left)),?_⟩
  rcases m.2.2.2.2.1 with ⟨ce,_⟩|⟨ce,_⟩
  · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp ce
    have n : r i ≠ r j := fun z => ne (ie (by simp [eq]) (by simp [eq]) z)
    rcases lt_or_gt_of_ne n with le|le
    · exact Or.inl ⟨i,j,eq,le⟩
    · exact Or.inl ⟨j,i,eq.trans (pair_comm _ _),le⟩
  · exact Or.inr (order_three ce r ie)

end LastShapes

end A401266Lean
