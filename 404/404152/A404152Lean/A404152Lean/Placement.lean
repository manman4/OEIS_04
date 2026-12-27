import A404152Lean.Stages

/-! A candidate remains represented while the second group is
inserted from largest to smallest. -/
namespace A404152Lean.Cone
open Finset

def Placed (D : Stage) (A T : Finset ℤ) : Prop :=
  ∃ (x : Point D.I) (v : D.I → ℤ), Interior x ∧ Represents D.output x ∧
    Reads D.read x v ∧ Function.Injective v ∧ Pattern D.odd v ∧ entries v = A ∪ T ∧
    ∀ i, D.anchor = some i → v i ∈ T

variable {D : Stage} {A B T : Finset ℤ} {n : ℕ} {o : Bool} {z : ℤ}

theorem Placed.located (h : Placed D A T) : Located D.layout (A ∪ T) := by
  obtain ⟨x,v,_,rep,r,_,_,e,_⟩ := h
  exact ⟨x,rep,v,r,e⟩

theorem start_placed (N : Policy) (card : A.card = n) (p : Positive A)
    (pat : ∀ z ∈ A, o = true ↔ z % 2 = 1) (cl : Clauses A (startSize o)) :
    Placed (start N n o) A ∅ := by
  obtain ⟨v,j,e,h⟩ := ordered_entries card p
  have u : Pattern (fun _ => o = true) v :=
    fun i => pat _ (by rw [← e]; exact mem_image_of_mem v (mem_univ i))
  have r := cumulative_reads v
  refine ⟨gaps v,v,h,?_,r,j,u,by rw [union_empty]; exact e,?_⟩
  · exact (single_iff (N _ cumulative) (filterFor_allowed r u) h j (maskOf_pattern u)
      (startSize o)).mpr (by rw [e]; exact cl)
  · intro i eq
    change (none : Option (Fin n)) = some i at eq
    cases eq

theorem more_placed (N : Policy) (old : Placed D A T)
    (fresh : z ∉ A ∪ T) (p : 0 < z) (sm : ∀ t ∈ T, z < t)
    (odd : o = false ↔ z % 2 = 1) (cl : Clauses (insert z (A ∪ T)) 6) :
    Placed (more N o D) A (insert z T) := by
  obtain ⟨x,v,h,rep,r,j,u,e,last⟩ := old
  let y := appendGap D.anchor x z
  let w := prepend z v
  let f := extendRead D.anchor D.read
  let b := prepend (o = false) D.odd
  let m := maskOf b
  have py : Interior y := by
    refine (append_interior _ _ _).mpr ⟨h,by exact_mod_cast p,?_⟩
    intro i hi
    rw [← D.last i hi x,r i]
    exact_mod_cast sm _ (last i hi)
  have rw' : Reads f y w := append_reads r D.anchor z
  have jw : Function.Injective w := prepend_injective j (by rwa [e])
  have bw : Pattern b w := by
    rintro (_ | i)
    · exact odd
    · exact u i
  have ew : entries w = insert z (A ∪ T) := by unfold w; rw [entries_prepend,e]
  have models : Models y (encode f m (added D.I o m)) := by
    apply (encode_iff (extend_ones D.ones D.last) py rw' jw (maskOf_pattern bw) _).mpr
    intro S i
    obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_filter.mp i).1
    rw [← ew] at cl
    exact cl _ (mem_powersetCard.mpr ⟨image_mono w s,(card_image_of_injective _ jw).trans c⟩)
  refine ⟨y,w,py,?_,rw',jw,bw,?_,?_⟩
  · exact (next_layer D.anchor D.valid (N _ f) _ _ (filterFor_allowed rw' bw) py).mpr
      ⟨by simpa only [y,project_append] using rep,(ordered_models _ false f m _ y).mpr models⟩
  · rw [union_insert]; exact ew
  · intro i hi
    have eq : (none : Option D.I) = i := Option.some.inj hi
    subst i
    exact mem_insert_self _ _

theorem series_placed (N : Policy) (card : A.card = n) (p : Positive A)
    (pat : ∀ z ∈ A, o = true ↔ z % 2 = 1) (cl : Clauses A (startSize o))
    (q : Positive B) (other : ∀ z ∈ B, o = false ↔ z % 2 = 1)
    (six : Clauses (A ∪ B) 6) : Placed (series N n o B.card) A B := by
  suffices ∀ k : ℕ, ∀ T ⊆ B, T.card = k → Placed (series N n o k) A T from
    this _ B (Subset.refl _) rfl
  intro k
  induction k with
  | zero =>
    intro T _ c
    rw [card_eq_zero.mp c,series]
    exact start_placed N card p pat cl
  | succ k ih =>
    intro T sub c
    have ne := card_pos.mp (show 0 < T.card by omega)
    let z := T.min' ne
    have zT : z ∈ T := min'_mem T ne
    have zB := sub zT
    have oz := other z zB
    have zA : z ∉ A := by
      intro i
      have a := pat z i
      cases o with
      | false => exact Bool.false_ne_true (a.mpr (oz.mp rfl))
      | true => exact Bool.false_ne_true (oz.mpr (a.mp rfl)).symm
    have smaller := ih (T.erase z) ((erase_subset z T).trans sub)
      (by rw [card_erase_of_mem zT,c]; rfl)
    have zz : z ∉ A ∪ T.erase z := by simp [zA]
    have lt : ∀ t ∈ T.erase z, z < t := by
      intro t ht
      obtain ⟨neq,mem⟩ := mem_erase.mp ht
      exact lt_of_le_of_ne (T.min'_le _ mem) (Ne.symm neq)
    have s : insert z (A ∪ T.erase z) ⊆ A ∪ B := by
      rw [← union_insert,insert_erase zT]
      exact union_subset_union (Subset.refl _) sub
    have rows6 : Clauses (insert z (A ∪ T.erase z)) 6 := by
      intro U i
      obtain ⟨u,d⟩ := mem_powersetCard.mp i
      exact six U (mem_powersetCard.mpr ⟨u.trans s,d⟩)
    have result := more_placed N smaller zz (q z zB) lt oz rows6
    rw [insert_erase zT] at result
    rw [series]
    exact result

end A404152Lean.Cone
