import A403114Lean.EightUpperBound

/-! Elementary reductions for the order-twelve upper bound.
The remaining finite assertion is stated as a condition, not proved here. -/
namespace A403114

/-- Absence of homogeneous four-sets bounds every homogeneous part by three. -/
theorem homogeneous_card_le_three_of_no_four {V : Type*} (G : SimpleGraph V)
    (hno : ∀ t : Finset V, t.card = 4 → ¬Homogeneous G (t : Set V))
    (s : Finset V) (hs : Homogeneous G (s : Set V)) : s.card ≤ 3 := by
  classical
  by_contra h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ s.card)
  exact hno t ht (homogeneous_mono hs (by exact hts))

/-- The easy branch: delete a homogeneous four-set and use the order-eight bound. -/
theorem twelve_le_four_of_homogeneous_four (G : SimpleGraph (Fin 12))
    (s : Finset (Fin 12)) (hs : s.card = 4)
    (hh : Homogeneous G (s : Set (Fin 12))) : cochromaticNumber G ≤ 4 := by
  classical
  have h := cochromaticNumber_le_delete_card G (s : Set (Fin 12)) hh
  have hcard (inst : Fintype (s : Set (Fin 12))) : @Fintype.card _ inst = 4 :=
    (@Fintype.card_of_finset' (Fin 12) (s : Set (Fin 12)) s
      (fun _ => Iff.rfl) inst).trans hs
  rw [hcard] at h
  norm_num [a_eight] at h
  exact h

/-- Four homogeneous colour classes partition the twelve vertices into triples. -/
def TriplePartition12 (G : SimpleGraph (Fin 12)) : Prop :=
  ∃ c : Fin 12 → Fin 4,
    (∀ i, Homogeneous G {v | c v = i}) ∧
    ∀ i, (Finset.univ.filter (fun v => c v = i)).card = 3

/-- Without a homogeneous four-set, every four-colouring has four triples. -/
theorem colorable_four_iff_triple_partition12 (G : SimpleGraph (Fin 12))
    (hno : ∀ s : Finset (Fin 12), s.card = 4 →
      ¬Homogeneous G (s : Set (Fin 12))) :
    Colorable G 4 ↔ TriplePartition12 G := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let part : Fin 4 → Finset (Fin 12) := fun i => Finset.univ.filter (fun v => c v = i)
    have hb (i : Fin 4) : (part i).card ≤ 3 := by
      apply homogeneous_card_le_three_of_no_four G hno
      apply homogeneous_mono (hc i)
      intro v hv
      exact (Finset.mem_filter.mp
        (show v ∈ Finset.univ.filter (fun v => c v = i) from hv)).2
    have hsum : ∑ i : Fin 4, (part i).card = 12 := by
      dsimp [part]
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    have hsum' : (part 0).card + (part 1).card + (part 2).card + (part 3).card = 12 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hsum
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    refine ⟨c, hc, ?_⟩
    intro i
    change (part i).card = 3
    fin_cases i
    · change (part 0).card = 3; omega
    · change (part 1).card = 3; omega
    · change (part 2).card = 3; omega
    · change (part 3).card = 3; omega
  · rintro ⟨c, hc, _⟩
    exact ⟨c, hc⟩

/-- Only graphs without homogeneous four-sets remain in the order-twelve bound. -/
theorem a_twelve_le_iff_no_four : a 12 ≤ 4 ↔
    ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      cochromaticNumber G ≤ 4 := by
  classical
  constructor
  · intro h G _
    exact (a_le_iff.mp h) G
  · intro h
    apply a_le_iff.mpr
    intro G
    by_cases hh : ∃ s : Finset (Fin 12), s.card = 4 ∧ Homogeneous G (s : Set (Fin 12))
    · obtain ⟨s, hs, hh⟩ := hh
      exact twelve_le_four_of_homogeneous_four G s hs hh
    · apply h G
      intro s hs hh'
      exact hh ⟨s, hs, hh'⟩

/-- The remaining finite task is exactly the existence of four homogeneous triples. -/
theorem a_twelve_le_iff_triple_partitions : a 12 ≤ 4 ↔
    ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      TriplePartition12 G := by
  classical
  rw [a_twelve_le_iff_no_four]
  constructor
  · intro h G hno
    have hu := h G hno
    have hl := order_le_cochromaticNumber_mul G
      (homogeneous_card_le_three_of_no_four G hno)
    have he : cochromaticNumber G = 4 := by
      simp only [Fintype.card_fin] at hl
      omega
    apply (colorable_four_iff_triple_partition12 G hno).mp
    simpa only [he] using colorable_cochromaticNumber G
  · intro h G hno
    exact cochromaticNumber_le_of_colorable
      ((colorable_four_iff_triple_partition12 G hno).mpr (h G hno))

/-- Connect the reduced order-twelve task and the order-twenty bound to all values. -/
theorem first_twenty_eight_of_triple_partitions_and_upper_twenty
    (h12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      TriplePartition12 G)
    (h20 : a 20 ≤ 6) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i :=
  first_twenty_eight_of_upper_twelve_and_twenty
    (a_twelve_le_iff_triple_partitions.mpr h12) h20

end A403114
