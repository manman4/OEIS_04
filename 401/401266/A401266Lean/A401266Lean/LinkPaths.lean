import A401266Lean.LinkComponents

/-! The degree criterion for paths and even cycles in the union of two disjoint matchings. On a connected component, each missing matching incidence costs one unit of degree deficit. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkComponents
variable {E M N : Family} {C A W : Points} {a b c d : ℕ}

theorem pieces (m : PairsOn V M) (C : Points) : PairsOn C (restrict M C) :=
  ⟨fun _ hp => (mem_restrict.mp hp).2, fun _ hp => m.size _ (mem_restrict.mp hp).1,
    fun _ hp _ hq => m.sep (mem_restrict.mp hp).1 (mem_restrict.mp hq).1⟩

def gaps (M : Family) (C : Points) := C \ (restrict M C).biUnion id

theorem local_gaps (c : Component V E C) (s : M ⊆ E) :
    gaps M C = C \ M.biUnion id := by
  ext i
  simp only [gaps,mem_sdiff,mem_biUnion,id_eq]
  constructor
  · rintro ⟨ic,h⟩
    exact ⟨ic,fun ⟨p,hp,ip⟩ => h ⟨p,mem_restrict.mpr ⟨hp,c.closed p (s hp) i ip ic⟩,ip⟩⟩
  · rintro ⟨ic,h⟩
    exact ⟨ic,fun ⟨p,hp,ip⟩ => h ⟨p,(mem_restrict.mp hp).1,ip⟩⟩

theorem gap_count (m : PairsOn V M) (C : Points) :
    (gaps M C).card + 2 * (restrict M C).card = C.card := by
  have k := pieces m C
  have l := card_le_card k.union_sub
  unfold gaps
  rw [card_sdiff_of_subset k.union_sub, k.union_card]
  rw [k.union_card] at l
  omega

theorem Component.profile (c : Component V (M ∪ N) C) (m : PairsOn V M) (n : PairsOn V N) :
    (gaps M C).card + (gaps N C).card = 0 ∨ (gaps M C).card + (gaps N C).card = 2 := by
  have bound := c.bound fun p hp => (mem_union.mp hp).elim (m.size p) (n.size p)
  have eq : restrict (M ∪ N) C = restrict M C ∪ restrict N C := by
    ext p
    simp only [mem_restrict,mem_union]
    tauto
  rw [eq] at bound
  have := card_union_le (restrict M C) (restrict N C)
  have := gap_count m C
  have := gap_count n C
  omega

theorem Component.separate (c : Component V (M ∪ N) C) (ne : C.card ≠ 1) :
    Disjoint (gaps M C) (gaps N C) := by
  rw [local_gaps c subset_union_left,local_gaps c subset_union_right]
  apply disjoint_left.mpr
  intro i hi hj
  have ic := (mem_sdiff.mp hi).1
  obtain ⟨p,hp,⟨z,hz⟩,_⟩ := c.cut {i} (singleton_subset_iff.mpr ic) (singleton_nonempty _)
    (fun eq => ne (by rw [← eq,card_singleton]))
  obtain ⟨ip,r⟩ := mem_inter.mp hz
  have zi := mem_singleton.mp r
  subst z
  rcases mem_union.mp (mem_restrict.mp hp).1 with h|h
  · exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,h,ip⟩)
  · exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨p,h,ip⟩)

/-- In a connected simple graph formed by two edge-disjoint matchings:
an isolated point, an even cycle (both matchings perfect), or a path
(two distinct endpoints of degree one, all other vertices of degree two). -/
def Shape (C : Points) (M N : Family) :=
  (C.card = 1 ∧ gaps M C = C ∧ gaps N C = C) ∨
  (C.card % 2 = 0 ∧ gaps M C = ∅ ∧ gaps N C = ∅) ∨
  (Disjoint (gaps M C) (gaps N C) ∧ (gaps M C ∪ gaps N C).card = 2)

theorem Component.shape (c : Component V (M ∪ N) C) (m : PairsOn V M) (n : PairsOn V N) :
    Shape C M N := by
  have a := gap_count m C
  have b := gap_count n C
  by_cases h : C.card = 1
  · exact .inl ⟨h,eq_of_subset_of_card_le (show gaps M C ⊆ C from sdiff_subset) (by omega),
      eq_of_subset_of_card_le (show gaps N C ⊆ C from sdiff_subset) (by omega)⟩
  have d := c.separate h
  rcases c.profile m n with zero|two
  · exact .inr (.inl ⟨by omega,card_eq_zero.mp (by omega),card_eq_zero.mp (by omega)⟩)
  · exact .inr (.inr ⟨d,(card_union_of_disjoint d).trans two⟩)

end LinkComponents

end A401266Lean
