import A403114Lean.Definitions

namespace A403114

/-- Executable test for a finite homogeneous vertex set. -/
def homogeneousB {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) : Bool :=
  decide ((∀ v ∈ s, ∀ w ∈ s, v≠w → G.Adj v w) ∨
    (∀ v ∈ s, ∀ w ∈ s, v≠w → ¬G.Adj v w))

theorem homogeneousB_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) :
    homogeneousB G s = true ↔ Homogeneous G (s : Set V) := by
  simp only [homogeneousB, decide_eq_true_eq, Homogeneous, Set.Pairwise,
    Finset.mem_coe]

/-- A cover may overlap: assigning each vertex to one of the containing parts
refines it to a genuine homogeneous partition without increasing its size. -/
def coverB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (parts : Fin k → Finset V) : Bool :=
  decide ((∀ v, ∃ i, v ∈ parts i) ∧ ∀ i, homogeneousB G (parts i) = true)

theorem coverB_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (parts : Fin k → Finset V)
    (h : coverB G parts = true) : Colorable G k := by
  classical
  have hc : (∀ v, ∃ i, v ∈ parts i) ∧
      (∀ i, homogeneousB G (parts i) = true) := by
    simpa [coverB] using h
  let c : V → Fin k := fun v => (hc.1 v).choose
  refine ⟨c, fun i => homogeneous_mono ((homogeneousB_iff G _).mp (hc.2 i)) ?_⟩
  intro v hv
  have hp := (hc.1 v).choose_spec
  change v ∈ parts (c v) at hp
  rwa [hv] at hp

theorem cochromaticNumber_le_of_coverB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (parts : Fin k → Finset V)
    (h : coverB G parts = true) : cochromaticNumber G ≤ k :=
  cochromaticNumber_le_of_colorable (coverB_sound G parts h)

end A403114
