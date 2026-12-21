import A401266Lean.AnchorTargets

/-! For three distinct rows, selecting common forward neighbors and selecting ordered compatible triples give the same output, including the orientation of the first row. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace CheckTriangles

structure Row where
  p : ℕ
  l : ℕ
  r : ℕ

def adj (ok : Row → Row → Prop) (x y : Row) :=
  [x.p,x.l,x.r] < [y.p,y.l,y.r] ∧ x.p ≠ y.p ∧ ok x y

def direct (ok : Row → Row → Prop) (x y z : Row) :=
  x.l < x.r ∧ x.p < y.p ∧ y.p < z.p ∧ ok x y ∧ ok x z ∧ ok y z

def triangle (ok : Row → Row → Prop) (x y z : Row) :=
  adj ok x y ∧ adj ok x z ∧ adj ok y z ∧ x.l ≤ x.r

theorem adj_iff (ok : Row → Row → Prop) (x y : Row) :
    adj ok x y ↔ x.p < y.p ∧ ok x y := by
  unfold adj
  constructor
  · rintro ⟨lt,ne,t⟩
    refine ⟨?_,t⟩
    exact (lt_or_gt_of_ne ne).resolve_right fun gt => lt.asymm (List.Lex.rel gt)
  · rintro ⟨lt,t⟩
    exact ⟨List.Lex.rel lt,lt.ne,t⟩

theorem same (ok : Row → Row → Prop) (x y z : Row) (ne : x.l ≠ x.r) :
    triangle ok x y z ↔ direct ok x y z := by
  simp only [triangle,direct,adj_iff]
  exact ⟨fun ⟨⟨ij,u⟩,⟨_,v⟩,⟨jk,w⟩,h⟩ => ⟨lt_of_le_of_ne h ne,ij,jk,u,v,w⟩,
    fun ⟨h,ij,jk,u,v,w⟩ => ⟨⟨ij,u⟩,⟨ij.trans jk,v⟩,⟨jk,w⟩,h.le⟩⟩

def missed (F M : Family) := F.filter (fun I => ∀ p ∈ M, ¬p ⊆ I)

theorem common_missed (F M N : Family) :
    missed F M ∩ missed F N = missed F (M ∪ N) := by
  ext I
  simp only [missed,mem_inter,mem_filter,mem_union]
  grind

theorem empty_iff (F M : Family) : missed F M = ∅ ↔ RowSearch.Hits F M := by
  simp only [RowSearch.Hits,missed,eq_empty_iff_forall_notMem,mem_filter]
  grind

theorem compatible {F₇ F₈ M N : Family} (good : RowSearch.Hits F₈ M) :
    Disjoint (missed (F₇ ∪ F₈) M) (missed (F₇ ∪ F₈) N) ↔
      RowSearch.Hits F₇ (M ∪ N) := by
  rw [disjoint_iff_inter_eq_empty,common_missed,empty_iff]
  constructor
  · exact fun hits t ht => hits t (mem_union_left _ ht)
  · intro hits t ht
    rcases mem_union.mp ht with a|b
    · exact hits t a
    · obtain ⟨p,hp,sub⟩ := good t b
      exact ⟨p,mem_union_left _ hp,sub⟩

variable {A X W : Points} {a b c d l r : ℕ} {M : Family}

theorem misses_row_local (away : Disjoint X ({a,b} : Points)) (sub : ∀ p ∈ M, p ⊆ X)
    (hl : l ∈ X) (hr : r ∈ X) (su : U ⊆ X) (sw : W ⊆ ({a,b} : Points)) :
    Free (insert {a,l} (insert {b,r} M)) (U ∪ W) ↔
      Free M U ∧ (a ∈ W → l ∉ U) ∧ (b ∈ W → r ∉ U) := by
  have off (x : ℕ) (hx : x ∈ X) : x ∉ W := fun m => disjoint_left.mp away hx (sw m)
  have na : a ∉ U := fun m => disjoint_left.mp away (su m) (by simp)
  have nb : b ∉ U := fun m => disjoint_left.mp away (su m) (by simp)
  have eq : Free M (U ∪ W) ↔ Free M U := by
    refine ⟨fun h => h.subset subset_union_left,?_⟩
    intro h p hp sp
    exact h p hp (fun _ z => (mem_union.mp (sp z)).resolve_right (off _ (sub p hp z)))
  rw [← eq]
  simp only [Free,mem_insert,forall_eq_or_imp,insert_subset_iff,singleton_subset_iff,mem_union]
  have nl := off l hl
  have nr := off r hr
  tauto

theorem misses_row (o : Oriented V H a b c d A X) (sub : ∀ p ∈ M, p ⊆ X)
    (hl : l ∈ X) (hr : r ∈ X) (su : U ⊆ X) (sw : W ⊆ ({a,b} : Points)) :
    Free (insert {a,l} (insert {b,r} M)) (U ∪ W) ↔
      Free M U ∧ (a ∈ W → l ∉ U) ∧ (b ∈ W → r ∉ U) :=
  misses_row_local (disjoint_left.mpr fun _ hm => o.flip.root_away hm) sub hl hr su sw

theorem pair_test (o : Oriented V H a b c d A X) (h : System V H)
    (hx : alpha X (restrict H X) = 6) (M N : Family) :
    Disjoint (missed (targets (base a b X) (restrict H (base a b X)) 7) M)
      (missed (targets (base a b X) (restrict H (base a b X)) 7) N) ↔
    ∀ U W : Points, U ⊆ X → Free (restrict H X) U → W ⊆ {a,b} →
      ((U.card = 5 ∧ W = {a,b}) ∨ (U.card = 6 ∧ W.card = 1)) →
      ¬ (Free M (U ∪ W) ∧ Free N (U ∪ W)) := by
  rw [disjoint_left]
  constructor
  · rintro sep U W sub fu sw sizes ⟨fm,fn⟩
    have t := (o.anchor_target (T := U ∪ W) h hx (Or.inl rfl)).mpr
      ⟨U,W,rfl,sub,fu,sw,by simpa using sizes⟩
    exact sep (mem_filter.mpr ⟨t,fm⟩) (mem_filter.mpr ⟨t,fn⟩)
  · intro test T hm hn
    obtain ⟨ht,fm⟩ := mem_filter.mp hm
    obtain ⟨U,W,rfl,sub,fu,sw,sizes⟩ := (o.anchor_target h hx (Or.inl rfl)).mp ht
    exact test U W sub fu sw (by simpa using sizes) ⟨fm,(mem_filter.mp hn).2⟩

end CheckTriangles

end A401266Lean
