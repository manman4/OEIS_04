import A403114Lean.Definitions

namespace A403114

/-- Complementing a graph exchanges the two kinds of homogeneous parts. -/
theorem homogeneous_compl_iff {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Homogeneous Gᶜ s ↔ Homogeneous G s := by
  constructor
  · rintro (h | h)
    · right
      intro v hv w hw hne
      exact ((G.compl_adj v w).mp (h hv hw hne)).2
    · left
      intro v hv w hw hne
      by_contra hn
      exact h hv hw hne ((G.compl_adj v w).mpr ⟨hne,hn⟩)
  · rintro (h | h)
    · right
      intro v hv w hw hne hadj
      exact ((G.compl_adj v w).mp hadj).2 (h hv hw hne)
    · left
      intro v hv w hw hne
      exact (G.compl_adj v w).mpr ⟨hne,h hv hw hne⟩

theorem colorable_compl_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Colorable Gᶜ k ↔ Colorable G k := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun i => (homogeneous_compl_iff G _).mp (hc i)⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,fun i => (homogeneous_compl_iff G _).mpr (hc i)⟩

theorem cochromaticNumber_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cochromaticNumber Gᶜ=cochromaticNumber G :=
  Nat.le_antisymm
    (cochromaticNumber_le_of_colorable
      ((colorable_compl_iff G _).mpr (colorable_cochromaticNumber G)))
    (cochromaticNumber_le_of_colorable
      ((colorable_compl_iff G _).mp (colorable_cochromaticNumber Gᶜ)))

end A403114
