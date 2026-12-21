import A401266Lean.ShapeLabels

/-! Reconstruct an induced restriction from its internal blocks and the two families of rows. The four terms correspond to zero, one, two, or three retained points from S. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

def liftRows (H : Family) (S B : Points) :=
  S.biUnion fun i => (row H B i).image (insert i)

theorem lift_iff :
    T ∈ liftRows H S B ↔ ∃ i ∈ S, ∃ p ∈ row H B i, insert i p = T := by
  simp only [liftRows,mem_biUnion,mem_image]

theorem lift_grade (m : T ∈ liftRows H S B) (sep : Disjoint S B) :
    (T ∩ S).card = 1 ∧ (T ∩ B).card = 2 := by
  obtain ⟨i,hi,p,hp,rfl⟩ := lift_iff.mp m
  obtain ⟨pb,sz,_⟩ := mem_row.mp hp
  have eq : (insert i p ∩ S) = {i} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    have no : z ∈ p → z ∉ S := fun hz => disjoint_right.mp sep (pb hz)
    grind
  have eq' : (insert i p ∩ B) = p := by
    ext z
    have no := disjoint_left.mp sep hi
    have sub : z ∈ p → z ∈ B := fun hz => pb hz
    simp only [mem_inter,mem_insert]
    grind
  rw [eq,eq',card_singleton,sz]
  exact ⟨rfl,rfl⟩

theorem single_lift (h : System V H) (ht : T ∈ H) (sub : T ⊆ B ∪ S)
    (one : (T \ B).card = 1) : T ∈ liftRows H S B := by
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  have m : i ∈ T \ B := by rw [eq]; simp
  obtain ⟨it,nb⟩ := mem_sdiff.mp m
  refine lift_iff.mpr ⟨i,(mem_union.mp (sub it)).resolve_left nb,T.erase i,
    mem_row.mpr ⟨?_,by rw [card_erase_of_mem it,h.triple _ ht],by rwa [insert_erase it]⟩,
      insert_erase it⟩
  intro z hz
  by_contra no
  obtain ⟨ne,zt⟩ := mem_erase.mp hz
  exact ne (mem_singleton.mp (eq ▸ (mem_sdiff.mpr ⟨zt,no⟩ : z ∈ T \ B)))

theorem lift_sub : liftRows H S B ⊆ restrict H (B ∪ S) := by
  intro t ht
  obtain ⟨i,hi,p,hp,rfl⟩ := lift_iff.mp ht
  exact mem_restrict.mpr ⟨(mem_row.mp hp).2.2,insert_subset (mem_union_right _ hi)
    ((mem_row.mp hp).1.trans subset_union_left)⟩

theorem assemble (h : System V H) (B S : Points) :
    restrict H (B ∪ S) =
      restrict H B ∪ liftRows H S B ∪ liftRows H B S ∪ restrict H S := by
  refine Subset.antisymm ?_ (union_subset (union_subset
    (union_subset (restrict_mono _ subset_union_left) lift_sub)
    (by rw [union_comm B S]; exact lift_sub)) (restrict_mono _ subset_union_right))
  intro t ht
  obtain ⟨m,sub⟩ := mem_restrict.mp ht
  by_cases bs : t ⊆ B
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_restrict.mpr ⟨m,bs⟩)))
  by_cases ss : t ⊆ S
  · exact mem_union_right _ (mem_restrict.mpr ⟨m,ss⟩)
  have bpos := card_pos.mpr (sdiff_nonempty.mpr bs)
  have spos := card_pos.mpr (sdiff_nonempty.mpr ss)
  have le : t \ S ⊆ t ∩ B := fun z hz => mem_inter.mpr
    ⟨(mem_sdiff.mp hz).1,(mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_right (mem_sdiff.mp hz).2⟩
  have := card_le_card le
  have := card_sdiff_add_card_inter t B
  have := h.triple t m
  apply mem_union_left
  by_cases one : (t \ B).card = 1
  · exact mem_union_left _ (mem_union_right _ (single_lift h m sub one))
  · exact mem_union_right _ (single_lift h m (by rwa [union_comm]) (by omega))

end LastShapes

end A401266Lean
