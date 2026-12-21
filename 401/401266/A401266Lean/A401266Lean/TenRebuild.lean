import A401266Lean.TenChoices

/-! Rebuild the core by adding the chosen block and lifting the three rows. The coverage test and disjointness are necessary before the rows can be emitted. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem System.rebuild_core (h : System V H) (hd : D ∈ H) :
    restrict H (B ∪ D) = insert D (restrict H B ∪ D.biUnion (fun x =>
      (row H B x).image (insert x))) := by
  ext p
  constructor
  · intro m
    obtain ⟨hp,sp⟩ := mem_restrict.mp m
    by_cases eq : p = D
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases sub : p ⊆ B
    · exact mem_union_left _ (mem_restrict.mpr ⟨hp,sub⟩)
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr sub
    obtain ⟨xp,xn⟩ := mem_sdiff.mp hx
    have xd := (mem_union.mp (sp xp)).resolve_left xn
    have er : p.erase x ⊆ B := by
      intro y hy
      obtain ⟨ne,yp⟩ := mem_erase.mp hy
      refine (mem_union.mp (sp yp)).resolve_right ?_
      intro yd
      exact eq (linear_iff_unique_pair.mp h.linear {y,x} (card_eq_two.mpr ⟨_,_,ne,rfl⟩) p hp D hd
        (insert_subset yp (singleton_subset_iff.mpr xp)) (insert_subset yd (singleton_subset_iff.mpr xd)))
    have hr : p.erase x ∈ row H B x := mem_row.mpr
      ⟨er,by rw [card_erase_of_mem xp,h.triple _ hp],by rwa [insert_erase xp]⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,xd,mem_image.mpr ⟨_,hr,insert_erase xp⟩⟩)
  · intro m
    rcases mem_insert.mp m with rfl|m
    · exact mem_restrict.mpr ⟨hd,subset_union_right⟩
    rcases mem_union.mp m with pB|row
    · exact mem_restrict.mpr ⟨(mem_restrict.mp pB).1,(mem_restrict.mp pB).2.trans subset_union_left⟩
    obtain ⟨x,xd,xm⟩ := mem_biUnion.mp row
    obtain ⟨q,hq,rfl⟩ := mem_image.mp xm
    exact mem_restrict.mpr ⟨(mem_row.mp hq).2.2,insert_subset (mem_union_right _ xd)
      ((mem_row.mp hq).1.trans subset_union_left)⟩

theorem Sides.core_tests (s : Sides V H a b c d X Y) (h : System V H)
    (hd : D ∈ restrict H X) (ay : alpha Y (restrict H Y) = 6) (ha : alpha V H ≤ 8) :
    let B := base a b Y
    CoreCover H B D ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (row H B x) (row H B y)) ∧
      restrict H (coreSet a b Y D) = insert D (restrict H Y ∪ D.biUnion (fun x =>
        (row H B x).image (insert x))) := by
  have o : Oriented V H a b c d X Y := Or.inl s
  obtain ⟨m,sub⟩ := mem_restrict.mp hd
  have sep := o.separate sub
  refine ⟨(h.core_cover_iff m sep (o.base_alpha h ay ha).le).mp
    ((alpha_restrict_le (o.core_sub sub)).trans ha),?_,?_⟩
  · intro i hi _ _ ne
    exact h.rows_disjoint (fun b => disjoint_left.mp sep b hi) ne
  · rw [coreSet,h.rebuild_core m,o.base_blocks h]

end A401266Lean
