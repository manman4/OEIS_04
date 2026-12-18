import A403799Lean.STSCheck

/-! Pair lookup on the completed triple systems used by build_third.
Only the off-diagonal entries are read. -/
namespace A403799
open Finset
open scoped Classical

abbrev Pt15 := Fin 15
abbrev Lookup15 := Pt15 → Pt15 → Pt15

structure ThirdTable (P : Blocks 15) (t : Lookup15) : Prop where
  size : ∀ A ∈ P, A.card = 3
  lookup : ∀ a b, a ≠ b → ∀ w, ({a,b,w} : Finset Pt15) ∈ P ↔ t a b = w

lemma third_size {T M} (h : Completed T M) :
    ∀ A ∈ adjoinRoot T M, A.card = 3 := by
  intro A hA
  rcases mem_union.mp hA with x|y
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp x
    rw [card_image_of_injective _ (Fin.succ_injective _),h.1 s hs]
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp y
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Fin.succ_injective _),h.2.1 s hs]

lemma pair_covered {T M} (h : Completed T M) {a b : Pt15} (ab : a ≠ b) :
    ∃ A ∈ adjoinRoot T M, a ∈ A ∧ b ∈ A := by
  have root (i : Fin 14) : ∃ A ∈ adjoinRoot T M, (0 : Pt15) ∈ A ∧ i.succ ∈ A := by
    obtain ⟨s,⟨hs,si⟩,_⟩ := h.2.2.1 i
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ hs),by simp,by simp [si]⟩
  by_cases ha : a = 0
  · subst a
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ab.symm
    exact root i
  by_cases hb : b = 0
  · subst b
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
    obtain ⟨A,m,x,y⟩ := root i
    exact ⟨A,m,y,x⟩
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb
  have ij : i ≠ j := fun e => ab (congrArg Fin.succ e)
  obtain ⟨s,⟨hs,sub⟩,_⟩ := h.2.2.2 {i,j} (mem_powersetCard.mpr ⟨subset_univ _,by simp [ij]⟩)
  have x := sub (show i ∈ ({i,j} : Finset (Fin 14)) by simp)
  have y := sub (show j ∈ ({i,j} : Finset (Fin 14)) by simp)
  rcases mem_union.mp hs with u|v
  · exact ⟨_,mem_union_left _ (mem_image_of_mem _ u),by simp [x],by simp [y]⟩
  · exact ⟨_,mem_union_right _ (mem_image_of_mem _ v),by simp [x],by simp [y]⟩

lemma triple_ne {a b c : Pt15} (sz : ({a,b,c} : Finset Pt15).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have le (x y : Pt15) : ({x,y} : Finset Pt15).card ≤ 2 := card_insert_le _ _
  refine ⟨?_,?_,?_⟩
  · rintro rfl; simp only [insert_idem] at sz; exact (le a c).not_gt (by omega)
  · rintro rfl; rw [insert_eq_of_mem (by simp : a ∈ ({b,a} : Finset Pt15))] at sz
    exact (le b a).not_gt (by omega)
  · rintro rfl; rw [insert_eq_of_mem (mem_singleton_self b)] at sz; exact (le a b).not_gt (by omega)

theorem table_exists {T M} (h : Completed T M) : ∃ t, ThirdTable (adjoinRoot T M) t := by
  have ex (a b : Pt15) : ∃ w, a ≠ b → ({a,b,w} : Finset Pt15) ∈ adjoinRoot T M := by
    by_cases ab : a = b
    · exact ⟨a,fun bad => (bad ab).elim⟩
    obtain ⟨A,m,x,y⟩ := pair_covered h ab
    have y' := mem_erase.mpr ⟨Ne.symm ab,y⟩
    obtain ⟨w,hw⟩ := card_eq_one.mp (show ((A.erase a).erase b).card = 1 by
      rw [card_erase_of_mem y',card_erase_of_mem x,third_size h A m])
    exact ⟨w,fun _ => by rw [← hw,insert_erase y',insert_erase x]; exact m⟩
  choose t ht using ex
  refine ⟨t,third_size h,?_⟩
  intro a b ab w
  have m := ht a b ab
  constructor
  · intro u
    have x := triple_ne (third_size h _ m)
    have y := triple_ne (third_size h _ u)
    exact third_completion h a b _ _ ab x.2.1 x.2.2 y.2.1 y.2.2 m u
  · rintro rfl; exact m

variable {P : Blocks 15} {t : Lookup15}

lemma lookup_ne (h : ThirdTable P t) {a b} (ab : a ≠ b) :
    a ≠ t a b ∧ b ≠ t a b :=
  (triple_ne (h.size _ ((h.lookup a b ab _).mpr rfl))).2

theorem lookup_undo (h : ThirdTable P t) (a c) (ac : a ≠ c) : t a (t a c) = c := by
  apply (h.lookup a _ (lookup_ne h ac).1 _).mp
  rw [pair_comm (t a c) c]
  exact (h.lookup a c ac _).mpr rfl

lemma lookup_swap (h : ThirdTable P t) {a b} (ab : a ≠ b) : t a b = t b a := by
  apply (h.lookup a b ab _).mp
  rw [insert_comm a b]
  exact (h.lookup b a ab.symm _).mpr rfl

end A403799
