import A403799Lean.ExactCover

/-! Search by an uncovered column. The pivot may depend on the
remaining columns, for example the least uncovered vertex. -/
namespace A403799
open Finset
variable {I X : Type} [DecidableEq I]

noncomputable def remaining (hit : I → X → Prop) (i : I) (C : Finset X) : Finset X := by
  classical
  exact C.filter fun y => ¬ hit i y

omit [DecidableEq I] in
lemma mem_remaining (hit : I → X → Prop) (i : I) (C : Finset X) (y : X) :
    y ∈ remaining hit i C ↔ y ∈ C ∧ ¬ hit i y := by
  classical
  exact mem_filter

/-- A branch in a search which removes precisely the columns of
each selected row. Every allowed pivot must have a continuing branch. -/
inductive Peels (hit : I → X → Prop) (legal : I → Prop)
    (pick : Finset X → X → Prop) : Finset I → Finset X → Prop
  | done : Peels hit legal pick ∅ ∅
  | step {S C} (non : C.Nonempty)
      (move : ∀ x ∈ C, pick C x →
        ∃ i ∈ S, legal i ∧ hit i x ∧ (∀ y, hit i y → y ∈ C))
      (next : ∀ x ∈ C, pick C x → ∀ i ∈ S, hit i x →
        Peels hit legal pick (S.erase i) (remaining hit i C)) :
      Peels hit legal pick S C

theorem peel_cover (hit : I → X → Prop) (legal : I → Prop)
    (pick : Finset X → X → Prop) (S : Finset I) (C : Finset X)
    (allowed : ∀ i ∈ S, legal i)
    (nonempty : ∀ i ∈ S, ∃ x, hit i x)
    (within : ∀ i ∈ S, ∀ x, hit i x → x ∈ C)
    (one : ∀ x ∈ C, ∃! i, i ∈ S ∧ hit i x) :
    Peels hit legal pick S C := by
  classical
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    by_cases h : C.Nonempty
    · apply Peels.step h
      · intro x hx _
        obtain ⟨i,⟨hi,haveX⟩,_⟩ := one x hx
        exact ⟨i,hi,allowed i hi,haveX,within i hi⟩
      intro x _ _ i hi _
      refine ih _ (erase_ssubset hi) _
          (fun j hj => allowed j (mem_erase.mp hj).2)
          (fun j hj => nonempty j (mem_erase.mp hj).2) ?_ ?_
      · intro j hj y hy
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        have cy := within j hj y hy
        exact (mem_remaining ..).mpr ⟨cy,fun a => ne ((one y cy).unique ⟨hj,hy⟩ ⟨hi,a⟩)⟩
      · intro y hy
        obtain ⟨cy,miss⟩ := (mem_remaining ..).mp hy
        obtain ⟨j,⟨hj,hj'⟩,u⟩ := one y cy
        exact ⟨j,⟨mem_erase.mpr ⟨fun e => miss (e ▸ hj'),hj⟩,hj'⟩,
          fun k hk => u k ⟨(mem_erase.mp hk.1).2,hk.2⟩⟩
    · have empty : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨x,hx⟩ := nonempty i hi
        exact h ⟨x,within i hi x hx⟩
      rw [empty,not_nonempty_iff_eq_empty.mp h]
      exact Peels.done

omit [DecidableEq I] in
/-- Translate an exact cover to unlabelled pieces, keeping the incidence
relation. This also supplies the concrete least-vertex branch. -/
theorem image_cover {Y : Type} [DecidableEq Y] {S : Finset I} {r : I → X → Prop}
    (h : Exact S r) (key : I → Y) (hit : Y → X → Prop)
    (eq : ∀ i ∈ S, ∀ x, hit (key i) x ↔ r i x) : Exact (S.image key) hit := by
  intro x
  obtain ⟨i,⟨hi,hx⟩,u⟩ := h x
  refine ⟨key i,⟨mem_image_of_mem key hi,(eq i hi x).mpr hx⟩,?_⟩
  rintro y ⟨hy,hb⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact congrArg key (u j ⟨hj,(eq j hj x).mp hb⟩)

end A403799
