import A403114Lean.ColorClasses

namespace A403114

attribute [local instance] Classical.propDecidable

noncomputable def classChoices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Set V) := by
  classical
  exact Finset.univ.filter (fun s => v ∈ s ∧ Homogeneous G s)

theorem mem_classChoices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (s : Set V) : s ∈ classChoices G v ↔ v ∈ s ∧ Homogeneous G s := by
  classical
  simp [classChoices]

theorem classChoices_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : (classChoices G v).Nonempty := by
  classical
  refine ⟨{v}, (mem_classChoices G v {v}).mpr ⟨rfl, ?_⟩⟩
  right
  intro x hx y hy hne
  exact False.elim (hne (hx.trans hy.symm))

theorem complement_card_lt {V : Type*} [Fintype V] {s : Set V} [DecidablePred s] {v : V}
    (hv : v ∈ s) : Fintype.card ↥(sᶜ) < Fintype.card V := by
  classical
  apply Fintype.card_lt_of_injective_of_notMem (fun w : ↥(sᶜ) => (w : V))
    Subtype.val_injective (b := v)
  rintro ⟨w, rfl⟩
  exact w.property hv

theorem cochromaticNumber_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    0 < cochromaticNumber G := by
  by_contra h
  have he : cochromaticNumber G = 0 := by omega
  have hc := colorable_cochromaticNumber G
  rw [he] at hc
  obtain ⟨c, _⟩ := hc
  exact Fin.elim0 (c v)

/-- Reference subset recurrence. The selected vertex can be any vertex;
in particular the least vertex used by the C implementation is valid.
The fuel is at least the number of vertices in the correctness theorem. -/
noncomputable def partitionDP (fuel : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact match fuel with
  | 0 => 0
  | q+1 =>
      if h : Fintype.card V = 0 then 0 else
      let v := Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h))
      (classChoices G v).inf' (classChoices_nonempty G v)
        (fun s => 1 + partitionDP q (G.induce sᶜ))

/-- The recurrence computes the original minimum partition size exactly. -/
theorem partitionDP_eq_cochromaticNumber (fuel : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfuel : Fintype.card V ≤ fuel) :
    partitionDP fuel G = cochromaticNumber G := by
  classical
  induction fuel generalizing V with
  | zero =>
      have hc : cochromaticNumber G = 0 := by
        have := cochromaticNumber_le_card G
        omega
      simpa [partitionDP] using hc.symm
  | succ q ih =>
      by_cases h : Fintype.card V = 0
      · have hc : cochromaticNumber G = 0 := by
          have := cochromaticNumber_le_card G
          omega
        simp [partitionDP, h, hc]
      · let v := Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h))
        have hrec (s : Set V) (hv : v ∈ s) :
            partitionDP q (G.induce sᶜ) = cochromaticNumber (G.induce sᶜ) := by
          apply ih
          have := complement_card_lt hv
          omega
        rw [partitionDP]
        simp only [h, dite_false]
        change (classChoices G v).inf' (classChoices_nonempty G v)
          (fun s => 1 + partitionDP q (G.induce sᶜ)) = cochromaticNumber G
        apply Nat.le_antisymm
        · have hpos := cochromaticNumber_pos G v
          have he : cochromaticNumber G = (cochromaticNumber G - 1) + 1 := by omega
          have hc := colorable_cochromaticNumber G
          rw [he] at hc
          obtain ⟨s, hv, hs, hc⟩ := colorable_remove_class hc v
          apply Finset.inf'_le_of_le _ ((mem_classChoices G v s).mpr ⟨hv, hs⟩)
          rw [hrec s hv]
          have := cochromaticNumber_le_of_colorable hc
          omega
        · apply Finset.le_inf'
          intro s hs
          obtain ⟨hv, hh⟩ := (mem_classChoices G v s).mp hs
          rw [hrec s hv]
          have := cochromaticNumber_le_of_colorable
            (colorable_add_class s hh (colorable_cochromaticNumber (G.induce sᶜ)))
          omega

end A403114
