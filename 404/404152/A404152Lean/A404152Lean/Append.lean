import A404152Lean.Single

/-! Append a new minimum in the second group. Only the old minimum
loses part of its gap. With no second group yet, no gap is split. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} [DecidableEq ι]

def appendGap (a : Option ι) (x : Point ι) (t : ℚ) : Point (Option ι)
  | none => t
  | some i => x i - if a = some i then t else 0

theorem project_append (a : Option ι) (x : Point ι) (t : ℚ) :
    project a (appendGap a x t) = x := by
  ext i
  simp [project,appendGap]

theorem append_project (a : Option ι) (y : Point (Option ι)) :
    appendGap a (project a y) (y none) = y := by
  ext i
  cases i <;> simp [appendGap,project]

theorem project_interior (a : Option ι) {y : Point (Option ι)} (p : Interior y) :
    Interior (project a y) := by
  intro i
  exact add_pos_of_pos_of_nonneg (p (some i)) (by split; exact (p none).le; exact le_rfl)

theorem append_interior (a : Option ι) (x : Point ι) (t : ℚ) :
    Interior (appendGap a x t) ↔ Interior x ∧ 0 < t ∧ ∀ i, a = some i → t < x i := by
  constructor
  · intro p
    refine ⟨by simpa only [project_append] using project_interior a p,p none,?_⟩
    intro i e
    simpa [appendGap,e,sub_pos] using p (some i)
  · rintro ⟨p,q,r⟩ (_ | i)
    · exact q
    · simp only [appendGap,sub_pos]
      split
      · exact r i ‹_›
      · exact p i

def extendRead (a : Option ι) (f : ι → Row ι) : Option ι → Row (Option ι)
  | none => LinearMap.proj (φ := fun _ : Option ι => ℚ) none
  | some i => (f i).comp (project a)

theorem extend_ones {a : Option ι} {f : ι → Row ι} (h : ReadsOnes f)
    (last : ∀ i, a = some i → ∀ x, f i x = x i) : ReadsOnes (extendRead a f) := by
  obtain ⟨d,nd,one⟩ := h
  refine ⟨appendGap a d 1,?_,?_⟩
  · rintro (_ | i)
    · exact zero_le_one
    · simp only [appendGap,sub_nonneg]
      split
      · rename_i e
        exact (show d i = 1 by rw [← last i e d,one]).ge
      · exact nd i
  · rintro (_ | i)
    · rfl
    · simp [extendRead,project_append,one]

def prepend {α : Type} (z : α) (v : ι → α) : Option ι → α
  | none => z
  | some i => v i

theorem append_reads {f : ι → Row ι} {x : Point ι} {v : ι → ℤ}
    (r : Reads f x v) (a : Option ι) (z : ℤ) :
    Reads (extendRead a f) (appendGap a x z) (prepend z v) := by
  rintro (_ | i)
  · rfl
  · simp only [extendRead,LinearMap.comp_apply,project_append,prepend,r i]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem entries_prepend (v : ι → ℤ) (z : ℤ) :
    entries (prepend z v) = insert z (entries v) := by
  ext t
  simp [entries,Option.exists,prepend,eq_comm]

omit [DecidableEq ι] in
theorem prepend_injective {v : ι → ℤ} {z : ℤ} (j : Function.Injective v)
    (fresh : z ∉ entries v) : Function.Injective (prepend z v) := by
  have ne : ∀ i, v i ≠ z := fun i e => fresh (mem_image.mpr ⟨i,mem_univ _,e⟩)
  rintro (_ | i) (_ | k) eq
  · rfl
  · exact (ne k eq.symm).elim
  · exact (ne i eq).elim
  · exact congrArg some (j eq)

end A404152Lean.Cone
