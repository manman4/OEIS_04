import A404254Lean.Allowed

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def unused (G : Graph) (x : ℕ) : Prop := ∀ i, ¬G.adj x i

theorem unused_reverse (h : G.unused x) (i : ℕ) : ¬G.adj i x :=
  fun a => h i (G.symm a)

theorem keep_unused (h : G.unused y) (xy : x ≠ y) (b : y ∉ s) :
    (G.attach x s).unused y := by
  intro i
  rintro (⟨e,_⟩|⟨_,_,a⟩|⟨_,_,a⟩)
  · exact xy e.symm
  · exact b a
  · exact h i a

theorem attach_row (b : x ∉ s) (G : Graph) (i : ℕ) :
    ((G.attach x s).adj x i ↔ i ∈ s) ∧ ((G.attach x s).adj i x ↔ i ∈ s) := by
  have p : (G.attach x s).adj x i ↔ i ∈ s := by
    by_cases a : i = x
    · subst i
      simp [b,Graph.loop]
    · simp [attach,a]
  exact ⟨p,flip.trans p⟩

theorem attach_undo (h : G.unused x) (X : Vertices) (i j : ℕ) :
    ((G.attach x X).attach x ∅).adj i j ↔ G.adj i j := by
  by_cases a : i = x
  · subst i
    simp [attach,h j]
  by_cases b : j = x
  · subst j
    simp [attach,unused_reverse h i]
  simp [attach,a,b]

theorem trial_undo (h : G.unused y) (xy : x ≠ y) (b : y ∉ s) (Y : Vertices)
    (i j : ℕ) :
    (((G.attach x s).attach y Y).attach y ∅).adj i j ↔ (G.attach x s).adj i j :=
  attach_undo (keep_unused h xy b) Y i j

theorem undo_both (a : G.unused x) (h : G.unused y) (xy : x ≠ y) (b : y ∉ s)
    (Y : Vertices) (i j : ℕ) :
    ((((G.attach x s).attach y Y).attach y ∅).attach x ∅).adj i j ↔ G.adj i j := by
  have e := trial_undo h xy b Y i j
  apply Iff.trans _ (attach_undo a s i j)
  exact or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl e)))

end A404254Lean.Graph
