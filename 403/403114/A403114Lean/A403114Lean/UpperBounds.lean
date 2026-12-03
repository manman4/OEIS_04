import A403114Lean.Monotonicity
import A403114Lean.ColorClasses

namespace A403114

attribute [local instance] Classical.propDecidable

/-- The labelled definition bounds every finite graph after relabelling. -/
theorem cochromaticNumber_le_a_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) : cochromaticNumber G ≤ a (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  have he : cochromaticNumber G = cochromaticNumber H := by
    apply cochromaticNumber_equiv e
    intro v w
    simp [H]
  rw [he]
  exact cochromaticNumber_le_a H

/-- Removing any homogeneous class yields an upper bound for the whole graph. -/
theorem cochromaticNumber_le_delete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Set V) [DecidablePred s] (hs : Homogeneous G s) :
    cochromaticNumber G ≤ cochromaticNumber (G.induce sᶜ) + 1 :=
  cochromaticNumber_le_of_colorable
    (colorable_add_class s hs (colorable_cochromaticNumber (G.induce sᶜ)))

/-- A homogeneous `r`-set lets us apply the previously known bound on `n-r`. -/
theorem cochromaticNumber_le_delete_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Set V) [DecidablePred s] (hs : Homogeneous G s) :
    cochromaticNumber G ≤ a (Fintype.card V - Fintype.card s) + 1 := by
  classical
  have h := (cochromaticNumber_le_delete G s hs).trans
    (Nat.add_le_add_right (cochromaticNumber_le_a_card (G.induce sᶜ)) 1)
  simpa only [Fintype.card_compl_set] using h

/-- The homogeneous-set removal rule used by the upper-bound table. -/
theorem a_le_of_homogeneous_size {n r : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), ∃ s : Finset (Fin n),
      s.card = r ∧ Homogeneous G (s : Set (Fin n))) :
    a n ≤ a (n-r)+1 := by
  classical
  apply a_le_iff.mpr
  intro G
  obtain ⟨s, hs, hh⟩ := h G
  simpa [hs] using cochromaticNumber_le_delete_card G (s : Set (Fin n)) hh

/-- Lower bounds are preserved by adding vertices, as in the witness propagation. -/
theorem lower_bound_propagates {m n k : ℕ} (hmn : m ≤ n) (hk : k ≤ a m) :
    k ≤ a n := hk.trans (a_mono hmn)

end A403114
