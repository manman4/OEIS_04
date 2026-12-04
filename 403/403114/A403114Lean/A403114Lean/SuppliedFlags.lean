import A403114Lean.FlagCountBridge

/-! Validate an externally supplied flag order. Validity, no repetitions and
agreement with the supplied total count imply completeness. The numbering
keeps this supplied order rather than imposing the reference enumeration. -/
namespace A403114

def flagEntryB (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) : Bool :=
  decide (s.card = 4) && (extractedConditions R s).isSome

theorem flagEntryB_iff (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) : flagEntryB R s = true ↔ s ∈ countedFlagSets R := by
  simp only [flagEntryB, Bool.and_eq_true, decide_eq_true_eq, mem_countedFlagSets,
    extracted_isSome_fixedPairs_iff]

/-- Check local validity and uniqueness, and compare the length with 873. -/
def suppliedFlagsCheckB (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) : Bool :=
  decide xs.Nodup && (xs.all (flagEntryB R) && decide (xs.length = 873))

theorem suppliedFlagsCheckB_iff (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) : suppliedFlagsCheckB R xs = true ↔
      xs.Nodup ∧ (∀ s ∈ xs, s ∈ countedFlagSets R) ∧ xs.length = 873 := by
  simp only [suppliedFlagsCheckB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, flagEntryB_iff]

/-- A valid subset with the same cardinality as the full counted set is the full set. -/
theorem suppliedFlagSets_eq_counted (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcount : (countedFlagSets R).card = 873)
    (hcheck : suppliedFlagsCheckB R xs = true) : xs.toFinset = countedFlagSets R := by
  obtain ⟨hn, hv, hl⟩ := (suppliedFlagsCheckB_iff R xs).mp hcheck
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    exact hv s (List.mem_toFinset.mp hs)
  · rw [hcount, List.toFinset_card_of_nodup hn, hl]

private theorem suppliedFlagEntry (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcheck : suppliedFlagsCheckB R xs = true)
    (s : Finset (Fin 20)) (hs : s ∈ xs) :
    s.card = 4 ∧ (extractedConditions R s).isSome = true := by
  have hv := (mem_countedFlagSets R s).mp (((suppliedFlagsCheckB_iff R xs).mp hcheck).2.1 s hs)
  exact ⟨hv.1, (extracted_isSome_fixedPairs_iff R s).mpr hv.2⟩

/-- Lift the supplied sets to typed flags without changing their order. -/
def checkedFlagList (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcheck : suppliedFlagsCheckB R xs = true) :
    List (ActiveFour (extractedConditions R)) :=
  xs.attach.map (fun s => ⟨s.val, suppliedFlagEntry R xs hcheck s.val s.property⟩)

theorem checkedFlagList_values (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcheck : suppliedFlagsCheckB R xs = true) :
    (checkedFlagList R xs hcheck).map Subtype.val = xs := by
  simp [checkedFlagList, List.map_map]

theorem checkedFlagList_nodup (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcheck : suppliedFlagsCheckB R xs = true) :
    (checkedFlagList R xs hcheck).Nodup := by
  unfold checkedFlagList
  apply (((suppliedFlagsCheckB_iff R xs).mp hcheck).1).attach.map
  intro x y h
  apply Subtype.ext
  exact congrArg (fun f : ActiveFour (extractedConditions R) => f.val) h

theorem checkedFlagList_length (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcheck : suppliedFlagsCheckB R xs = true) :
    (checkedFlagList R xs hcheck).length = 873 := by
  simpa [checkedFlagList] using ((suppliedFlagsCheckB_iff R xs).mp hcheck).2.2

theorem checkedFlagList_complete (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcount : (countedFlagSets R).card = 873)
    (hcheck : suppliedFlagsCheckB R xs = true) (f : ActiveFour (extractedConditions R)) :
    f ∈ checkedFlagList R xs hcheck := by
  have hm : f.val ∈ countedFlagSets R := (mem_countedFlagSets R f.val).mpr
    ⟨f.property.1, (extracted_isSome_fixedPairs_iff R f.val).mp f.property.2⟩
  have hx : f.val ∈ xs := by
    apply List.mem_toFinset.mp
    rw [suppliedFlagSets_eq_counted R xs hcount hcheck]
    exact hm
  exact List.mem_map.mpr ⟨⟨f.val, hx⟩, by simp, rfl⟩

/-- Local checks and the total count supply a bijection using the external order. -/
def suppliedNumbering937 (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcount : (countedFlagSets R).card = 873)
    (hcheck : suppliedFlagsCheckB R xs = true) :
    ReducedTwentyVariable (extractedConditions R) ≃ Fin 937 :=
  numbering937 (extractedConditions R) (checkedFlagList R xs hcheck)
    (checkedFlagList_complete R xs hcount hcheck) (checkedFlagList_nodup R xs hcheck)
    (checkedFlagList_length R xs hcheck)

theorem suppliedNumbering937_cross_val (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcount : (countedFlagSets R).card = 873)
    (hcheck : suppliedFlagsCheckB R xs = true) (i : Fin 4) (j : Fin 16) :
    (suppliedNumbering937 R xs hcount hcheck (Sum.inl (i, j))).val = i.val * 16 + j.val := by
  rw [suppliedNumbering937, numbering937_val]
  exact sequentialTwentyNumbering_cross_val _ _ _ _ i j

theorem suppliedNumbering937_flag_position (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (xs : List (Finset (Fin 20))) (hcount : (countedFlagSets R).card = 873)
    (hcheck : suppliedFlagsCheckB R xs = true) (k : Fin (checkedFlagList R xs hcheck).length) :
    (suppliedNumbering937 R xs hcount hcheck
      (Sum.inr ((checkedFlagList R xs hcheck).get k))).val = 64 + k.val := by
  rw [suppliedNumbering937, numbering937_val]
  exact sequentialTwentyNumbering_flag_position _ _ _ _ k

/-- Checked supplied flag orders support the 937-variable token-input interface. -/
theorem first_twenty_eight_of_supplied_flags {p : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (hcomplete16 : RearCatalogueComplete rearCase)
    (hcount : ∀ i : Fin 2, (countedFlagSets (rearCase i)).card = 873)
    (flags : Fin 2 → List (Finset (Fin 20)))
    (hflags : ∀ i, suppliedFlagsCheckB (rearCase i) (flags i) = true)
    (tokens : Fin 2 → List ℤ)
    (hchecked : ∀ i, checkedTwentyTokensB (@extractedConditions (rearCase i) (inferInstance))
      (prunedReducedBlocks (@extractedConditions (rearCase i) (inferInstance)))
      (suppliedNumbering937 (rearCase i) (flags i) (hcount i) (hflags i)) (tokens i) = true)
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  apply first_twenty_eight_of_upper_twelve_and_twenty h12
  apply a_twenty_le_of_reduced_cnf_unsat h12 rearCase (fun i => inferInstance) hcomplete16
  intro i hw
  obtain ⟨input, hd, hm⟩ := (checkedTwentyTokensB_iff
    (extractedConditions (rearCase i)) (prunedReducedBlocks (extractedConditions (rearCase i)))
    (suppliedNumbering937 (rearCase i) (flags i) (hcount i) (hflags i)) (tokens i)).mp (hchecked i)
  have hv := (forwardMatchingInput_equisatisfiable (extractedConditions (rearCase i))
    (suppliedNumbering937 (rearCase i) (flags i) (hcount i) (hflags i)) input
    ((prunedMatchingInput_iff _ _ _).mp hm)).mpr hw
  obtain ⟨raw, hp, hdecoded⟩ := decodeDimacsTokens_success (tokens i) input hd
  exact ((dimacsTokensUnsat_iff (tokens i) raw hp).mp (hunsat i))
    ((decodedDimacsCNF_equisatisfiable raw input hdecoded).mpr hv)

end A403114
