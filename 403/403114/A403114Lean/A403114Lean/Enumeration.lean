import A403114Lean.SubsetDP

namespace A403114

/-- Exhaustive finite graph enumeration combined with the subset recurrence. -/
theorem a_eq_max_partitionDP (n : ℕ) :
    a n = Finset.univ.sup (fun G : SimpleGraph (Fin n) => partitionDP n G) := by
  classical
  apply Finset.sup_congr rfl
  intro G _
  symm
  apply partitionDP_eq_cochromaticNumber
  simp

/-- Isomorphic representatives suffice; no assertion about an external graph
catalogue's completeness is built into this theorem. -/
theorem a_eq_sup_representatives {n : ℕ} (R : Finset (SimpleGraph (Fin n)))
    (hR : ∀ G : SimpleGraph (Fin n), ∃ H ∈ R, ∃ e : Fin n ≃ Fin n,
      ∀ v w, G.Adj v w ↔ H.Adj (e v) (e w)) :
    a n = R.sup (fun G => cochromaticNumber G) := by
  classical
  apply Nat.le_antisymm
  · apply a_le_iff.mpr
    intro G
    obtain ⟨H, hH, e, he⟩ := hR G
    rw [cochromaticNumber_equiv e he]
    exact Finset.le_sup hH
  · apply Finset.sup_le
    intro G _
    exact cochromaticNumber_le_a G

end A403114
