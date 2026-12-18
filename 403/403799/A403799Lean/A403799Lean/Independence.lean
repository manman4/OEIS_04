import A403799Lean.SmallValues

/-! The optional packing-count check. Working over any commutative
semiring includes formal polynomials and truncated coefficient rings. -/
namespace A403799.Count
open Finset
variable {V R : Type} [DecidableEq V] [CommSemiring R]
variable (E : V → V → Prop) [DecidableRel E] (z : R)

def Free (A : Finset V) := ∀ x ∈ A, ∀ y ∈ A, ¬ E x y

def sets (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, ¬ E x y

def poly (S : Finset V) := ∑ A ∈ sets E S, z ^ A.card

omit [DecidableEq V] in
lemma mem_sets {S A : Finset V} : A ∈ sets E S ↔ A ⊆ S ∧ Free E A := by
  simp only [sets,mem_filter,mem_powerset,Free]

omit [DecidableEq V] [DecidableRel E] in
lemma free_sub {A B : Finset V} (s : A ⊆ B) (h : Free E B) : Free E A :=
  fun x hx y hy => h x (s hx) y (s hy)

def rest (S : Finset V) (v : V) := (S.erase v).filter fun w => ¬ E v w

theorem deletion (sym : Symmetric E) (irr : Irreflexive E) {S : Finset V} {v : V}
    (hv : v ∈ S) :
    poly E z S = poly E z (S.erase v) + z * poly E z (rest E S v) := by
  unfold poly
  rw [← sum_filter_add_sum_filter_not (sets E S) (fun A => v ∈ A),add_comm,mul_sum]
  apply congrArg₂ (· + ·)
  · have eq : ((sets E S).filter fun A => v ∉ A) = sets E (S.erase v) := by
      ext A; simp only [mem_filter,mem_sets,subset_erase]; tauto
    rw [eq]
  · symm
    apply sum_bij (fun A _ => insert v A)
    · intro A hA
      obtain ⟨sub,free⟩ := (mem_sets E).mp hA
      have a : ∀ x ∈ A, x ∈ S ∧ ¬ E v x :=
        fun x hx => ⟨(mem_erase.mp (mem_filter.mp (sub hx)).1).2,(mem_filter.mp (sub hx)).2⟩
      refine mem_filter.mpr ⟨(mem_sets E).mpr ⟨insert_subset hv (fun x hx => (a x hx).1),?_⟩,
        mem_insert_self ..⟩
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|xa <;> rcases mem_insert.mp hy with rfl|ya
      · exact irr _
      · exact (a _ ya).2
      · exact fun e => (a _ xa).2 (sym e)
      · exact free _ xa _ ya
    · intro A ha B hb eq
      have no : ∀ C ∈ sets E (rest E S v), v ∉ C := fun C h hc =>
        (mem_erase.mp (mem_filter.mp (((mem_sets E).mp h).1 hc)).1).1 rfl
      simpa [no A ha,no B hb] using congrArg (fun T => erase T v) eq
    · intro A h
      obtain ⟨ha,hv'⟩ := mem_filter.mp h
      obtain ⟨s,f⟩ := (mem_sets E).mp ha
      refine ⟨A.erase v,(mem_sets E).mpr ⟨?_,free_sub E (erase_subset _ _) f⟩,
        insert_erase hv'⟩
      intro x hx
      obtain ⟨ne,xh⟩ := mem_erase.mp hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,s xh⟩,f _ hv' _ xh⟩
    · intro A h
      have no : v ∉ A := fun hc =>
        (mem_erase.mp (mem_filter.mp (((mem_sets E).mp h).1 hc)).1).1 rfl
      rw [card_insert_of_notMem no,pow_succ,mul_comm]

theorem factor (sym : Symmetric E) {S T : Finset V} (dis : Disjoint S T)
    (apart : ∀ x ∈ S, ∀ y ∈ T, ¬ E x y) :
    poly E z (S ∪ T) = poly E z S * poly E z T := by
  unfold poly
  rw [sum_mul_sum,← sum_product']
  symm
  have cut : ∀ p ∈ (sets E S) ×ˢ (sets E T),
      (p.1 ∪ p.2) ∩ S = p.1 ∧ (p.1 ∪ p.2) ∩ T = p.2 := by
    rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have a := ((mem_sets E).mp ha).1
    have b := ((mem_sets E).mp hb).1
    have d := disjoint_left.mp dis
    constructor <;> ext x <;> simp only [mem_inter,mem_union] <;> grind
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨sa,fa⟩ := (mem_sets E).mp ha
    obtain ⟨sb,fb⟩ := (mem_sets E).mp hb
    refine (mem_sets E).mpr ⟨union_subset_union sa sb,?_⟩
    intro x hx y hy
    rcases mem_union.mp hx with x1|x2 <;> rcases mem_union.mp hy with y1|y2
    · exact fa _ x1 _ y1
    · exact apart _ (sa x1) _ (sb y2)
    · exact fun e => apart _ (sa y1) _ (sb x2) (sym e)
    · exact fb _ x2 _ y2
  · intro p hp q hq eq
    exact Prod.ext (by rw [← (cut p hp).1,eq,(cut q hq).1])
      (by rw [← (cut p hp).2,eq,(cut q hq).2])
  · intro A ha
    obtain ⟨s,f⟩ := (mem_sets E).mp ha
    refine ⟨(A ∩ S,A ∩ T),mem_product.mpr
      ⟨(mem_sets E).mpr ⟨inter_subset_right,free_sub E inter_subset_left f⟩,
       (mem_sets E).mpr ⟨inter_subset_right,free_sub E inter_subset_left f⟩⟩,?_⟩
    exact (inter_union_distrib_left A S T).symm.trans (inter_eq_left.mpr s)
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    rw [card_union_of_disjoint (dis.mono ((mem_sets E).mp a).1 ((mem_sets E).mp b).1),pow_add]

omit [DecidableEq V] in
@[simp] theorem empty : poly E z ∅ = 1 := by
  have h : sets E ∅ = {∅} := by
    ext A
    rw [mem_sets,subset_empty,mem_singleton]
    exact ⟨And.left,fun e => ⟨e,by subst A; simp [Free]⟩⟩
  simp [poly,h]

theorem complete (irr : Irreflexive E) (S : Finset V)
    (all : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) :
    poly E z S = 1 + S.card • z := by
  have eq : sets E S = insert ∅ (S.image fun v => ({v} : Finset V)) := by
    ext A; rw [mem_sets,mem_insert,mem_image]
    constructor
    · rintro ⟨sub,f⟩
      rcases A.eq_empty_or_nonempty with h|⟨v,hv⟩
      · exact Or.inl h
      refine Or.inr ⟨v,sub hv,?_⟩
      ext x; rw [mem_singleton]
      exact ⟨fun e => e ▸ hv,fun h => Classical.byContradiction fun ne => f _ h _ hv (all _ (sub h) _ (sub hv) ne)⟩
    · rintro (rfl|⟨v,hv,rfl⟩)
      · simp [Free]
      · simp [Free,hv,irr v]
  rw [poly,eq,sum_insert (by simp),sum_image (by intro x _ y _ h; simpa using h)]
  simp
end A403799.Count
