import A403114Lean.CatalogueBridge

/-! Mathematical reductions preceding the external order-twenty computation.
The final finite obstruction check remains an explicit hypothesis. -/
namespace A403114

/-- Delete a finite homogeneous set and bound the remaining graph by its order. -/
theorem cochromaticNumber_le_delete_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Finset V) (hs : Homogeneous G (s : Set V)) :
    cochromaticNumber G ≤ a (Fintype.card V - s.card) + 1 := by
  classical
  have h := cochromaticNumber_le_delete_card G (s : Set V) hs
  have hcard (inst : Fintype (s : Set V)) : @Fintype.card _ inst = s.card :=
    @Fintype.card_of_finset' V (s : Set V) s (fun _ => Iff.rfl) inst
  rwa [hcard] at h

/-- The complement of a finite vertex set has the expected remaining order. -/
theorem card_compl_finset {V : Type*} [Fintype V] (s : Finset V)
    [Fintype ↥((s : Set V)ᶜ)] :
    Fintype.card ↥((s : Set V)ᶜ) = Fintype.card V - s.card := by
  classical
  rw [Fintype.card_compl_set]
  have hcard (inst : Fintype (s : Set V)) : @Fintype.card _ inst = s.card :=
    @Fintype.card_of_finset' V (s : Set V) s (fun _ => Iff.rfl) inst
  rw [hcard]

/-- Deleting a homogeneous triple propagates the order-twelve bound to order fifteen. -/
theorem a_fifteen_le_of_twelve (h12 : a 12 ≤ 4) : a 15 ≤ 5 := by
  have h := a_le_remove_three (n := 15) (by decide)
  norm_num at h
  omega

/-- A homogeneous five-set makes a twenty-vertex graph six-colourable. -/
theorem twenty_le_six_of_homogeneous_five (h12 : a 12 ≤ 4)
    (G : SimpleGraph (Fin 20)) (s : Finset (Fin 20))
    (hs : s.card = 5) (hh : Homogeneous G (s : Set (Fin 20))) :
    cochromaticNumber G ≤ 6 := by
  have h := cochromaticNumber_le_delete_finset G s hh
  have hu := a_fifteen_le_of_twelve h12
  norm_num [hs] at h
  omega

/-- A second homogeneous four-set in the remainder gives two disjoint parts. -/
theorem twenty_le_six_of_two_homogeneous_fours (h12 : a 12 ≤ 4)
    (G : SimpleGraph (Fin 20)) (s : Finset (Fin 20))
    (hs : s.card = 4) (hh : Homogeneous G (s : Set (Fin 20)))
    (t : Finset ↥((s : Set (Fin 20))ᶜ)) (ht : t.card = 4)
    (hht : Homogeneous (G.induce ((s : Set (Fin 20))ᶜ)) (t : Set ↥((s : Set (Fin 20))ᶜ))) :
    cochromaticNumber G ≤ 6 := by
  classical
  have hfirst := cochromaticNumber_le_delete G (s : Set (Fin 20)) hh
  have hsecond := cochromaticNumber_le_delete_finset
    (G.induce ((s : Set (Fin 20))ᶜ)) t hht
  have hcard (inst : Fintype ↥((s : Set (Fin 20))ᶜ)) : @Fintype.card _ inst = 16 := by
    letI := inst
    simpa only [Fintype.card_fin, hs, Nat.reduceSub] using card_compl_finset s
  rw [hcard, ht] at hsecond
  norm_num at hsecond
  have hbound : cochromaticNumber (G.induce ((s : Set (Fin 20))ᶜ)) ≤ 5 :=
    hsecond.trans (Nat.add_le_add_right h12 1)
  exact hfirst.trans (Nat.add_le_add_right hbound 1)

/-- A hypothetical value at least seven has exactly the restrictions used next. -/
theorem reduced_twenty_case_of_seven_le (h12 : a 12 ≤ 4)
    (G : SimpleGraph (Fin 20)) (hseven : 7 ≤ cochromaticNumber G) :
    (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous G (u : Set (Fin 20))) ∧
    ∃ s : Finset (Fin 20), s.card = 4 ∧ Homogeneous G (s : Set (Fin 20)) ∧
      ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
        ¬Homogeneous (G.induce ((s : Set (Fin 20))ᶜ)) (t : Set ↥((s : Set (Fin 20))ᶜ)) := by
  constructor
  · intro u hu hh
    have h := twenty_le_six_of_homogeneous_five h12 G u hu hh
    omega
  · obtain ⟨s, hs, hh⟩ := exists_homogeneous_four (by decide : 20 ≤ 20) G
    refine ⟨s, hs, hh, ?_⟩
    intro t ht hht
    have h := twenty_le_six_of_two_homogeneous_fours h12 G s hs hh t ht hht
    omega

/-- Supplying the remaining finite case proves the original order-twenty bound. -/
theorem a_twenty_le_of_reduced_cases (h12 : a 12 ≤ 4)
    (hfinite : ∀ G : SimpleGraph (Fin 20),
      (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous G (u : Set (Fin 20))) →
      (∃ s : Finset (Fin 20), s.card = 4 ∧ Homogeneous G (s : Set (Fin 20)) ∧
        ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
          ¬Homogeneous (G.induce ((s : Set (Fin 20))ᶜ)) (t : Set ↥((s : Set (Fin 20))ᶜ))) →
      cochromaticNumber G ≤ 6) : a 20 ≤ 6 := by
  apply a_le_iff.mpr
  intro G
  by_contra h
  have hseven : 7 ≤ cochromaticNumber G := by omega
  obtain ⟨hfive, hfour⟩ := reduced_twenty_case_of_seven_le h12 G hseven
  have hu := hfinite G hfive hfour
  omega

/-- Taking an induced subgraph commutes with graph complementation. -/
private theorem induce_compl_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Gᶜ.induce s = (G.induce s)ᶜ := by
  ext v w
  simp only [SimpleGraph.induce_adj, SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hne, hn⟩
    exact ⟨fun h => hne (congrArg Subtype.val h), hn⟩
  · rintro ⟨hne, hn⟩
    exact ⟨fun h => hne (Subtype.ext h), hn⟩

/-- Complement if necessary so the selected homogeneous four-set is a clique. -/
theorem normalized_twenty_case_of_seven_le (h12 : a 12 ≤ 4)
    (G : SimpleGraph (Fin 20)) (hseven : 7 ≤ cochromaticNumber G) :
    ∃ H : SimpleGraph (Fin 20), cochromaticNumber H = cochromaticNumber G ∧
      (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous H (u : Set (Fin 20))) ∧
      ∃ s : Finset (Fin 20), s.card = 4 ∧ (s : Set (Fin 20)).Pairwise H.Adj ∧
        ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
          ¬Homogeneous (H.induce ((s : Set (Fin 20))ᶜ))
            (t : Set ↥((s : Set (Fin 20))ᶜ)) := by
  obtain ⟨hfive, s, hs, hh, hrest⟩ := reduced_twenty_case_of_seven_le h12 G hseven
  rcases hh with hclique | hindependent
  · exact ⟨G, rfl, hfive, s, hs, hclique, hrest⟩
  · refine ⟨Gᶜ, cochromaticNumber_compl G, ?_, s, hs, ?_, ?_⟩
    · intro u hu hh
      exact hfive u hu ((homogeneous_compl_iff G _).mp hh)
    · intro v hv w hw hne
      exact (G.compl_adj v w).mpr ⟨hne, hindependent hv hw hne⟩
    · intro t ht hh
      rw [induce_compl_eq] at hh
      exact hrest t ht ((homogeneous_compl_iff _ _).mp hh)

/-- A finite check of the clique-normalized cases suffices for the upper bound. -/
theorem a_twenty_le_of_normalized_cases (h12 : a 12 ≤ 4)
    (hfinite : ∀ H : SimpleGraph (Fin 20),
      (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous H (u : Set (Fin 20))) →
      (∃ s : Finset (Fin 20), s.card = 4 ∧ (s : Set (Fin 20)).Pairwise H.Adj ∧
        ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
          ¬Homogeneous (H.induce ((s : Set (Fin 20))ᶜ))
            (t : Set ↥((s : Set (Fin 20))ᶜ))) →
      cochromaticNumber H ≤ 6) : a 20 ≤ 6 := by
  apply a_le_iff.mpr
  intro G
  by_contra h
  have hseven : 7 ≤ cochromaticNumber G := by omega
  obtain ⟨H, heq, hfive, hfour⟩ := normalized_twenty_case_of_seven_le h12 G hseven
  have hu := hfinite H hfive hfour
  rw [heq] at hu
  omega

/-- Catalogue and remaining finite-case obligations are explicit all the way to the data. -/
theorem first_twenty_eight_of_catalogue_and_normalized_cases {m : ℕ}
    (R : Fin m → SimpleGraph (Fin 12)) (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin 4 → Finset (Fin 12))
    (hcomplete : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R i))
    (hchecked : catalogueCoversB R D parts = true)
    (hfinite : ∀ H : SimpleGraph (Fin 20),
      (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous H (u : Set (Fin 20))) →
      (∃ s : Finset (Fin 20), s.card = 4 ∧ (s : Set (Fin 20)).Pairwise H.Adj ∧
        ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
          ¬Homogeneous (H.induce ((s : Set (Fin 20))ᶜ))
            (t : Set ↥((s : Set (Fin 20))ᶜ))) →
      cochromaticNumber H ≤ 6) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R D parts hcomplete hchecked
  exact first_twenty_eight_of_upper_twelve_and_twenty h12
    (a_twenty_le_of_normalized_cases h12 hfinite)

end A403114
