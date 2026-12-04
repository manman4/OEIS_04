import A403114Lean.RearCases

/-! Connect counts by a common fixed-edge colour to the complete active-flag
list. Concrete numerical counts are explicit inputs; they are not recomputed
in the kernel. The resulting numbering can be used with 937-variable inputs. -/
namespace A403114

/-- All fixed internal pairs agree with one proposed homogeneous colour. -/
def FixedPairsCompatible (R : SimpleGraph (Fin 16)) (s : Finset (Fin 20)) (col : Bool) : Prop :=
  (∀ i ∈ frontPart s, ∀ j ∈ frontPart s, i ≠ j → col = true) ∧
    (∀ i ∈ rearPart s, ∀ j ∈ rearPart s, i ≠ j → (R.Adj i j ↔ col = true))

instance (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) (col : Bool) : Decidable (FixedPairsCompatible R s col) := by
  unfold FixedPairsCompatible
  infer_instance

theorem fixedPairsCompatible_iff (R : SimpleGraph (Fin 16))
    (s : Finset (Fin 20)) (col : Bool) :
    FixedPairsCompatible R s col ↔ FixedColourCompatible R s col := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    by_cases hc : col = true
    · exact Or.inl hc
    · right
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hn
      exact hc (h.1 i hi j hj hn)
  · intro h
    refine ⟨?_, h.2⟩
    intro i hi j hj hn
    rcases h.1 with hc | hc
    · exact hc
    · exact (hn (Finset.card_le_one.mp hc i hi j hj)).elim

/-- Four vertices in two blocks always contain a fixed internal pair. -/
theorem four_has_internal_pair (s : Finset (Fin 20)) (hs : s.card = 4) :
    2 ≤ (frontPart s).card ∨ 2 ≤ (rearPart s).card := by
  have h := card_parts s
  omega

/-- The direct fixed-edge criterion agrees exactly with the condition extractor. -/
theorem extracted_isSome_fixedPairs_iff (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) :
    (extractedConditions R s).isSome = true ↔
      FixedPairsCompatible R s true ∨ FixedPairsCompatible R s false := by
  rw [fixedPairsCompatible_iff, fixedPairsCompatible_iff]
  by_cases ht : FixedColourCompatible R s true
  · simp [extractedConditions, ht]
  · by_cases hf : FixedColourCompatible R s false
    · simp [extractedConditions, ht, hf]
    · simp [extractedConditions, ht, hf]

/-- The finite set counted by the direct program's mathematical criterion. -/
def countedFlagSets (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj] : Finset (Finset (Fin 20)) :=
  ((Finset.univ : Finset (Fin 20)).powersetCard 4).filter
    (fun s => FixedPairsCompatible R s true ∨ FixedPairsCompatible R s false)

theorem mem_countedFlagSets (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) :
    s ∈ countedFlagSets R ↔ s.card = 4 ∧
      (FixedPairsCompatible R s true ∨ FixedPairsCompatible R s false) := by
  simp [countedFlagSets]

theorem activeFlagSets_toFinset_eq_counted (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj] :
    (activeFlagSets (extractedConditions R)).toFinset = countedFlagSets R := by
  ext s
  simp only [List.mem_toFinset, mem_activeFlagSets, mem_countedFlagSets,
    extracted_isSome_fixedPairs_iff]

/-- Enumeration has no repetitions, so its length is the cardinality of the counted set. -/
theorem executableFlagList_length_eq_counted (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj] :
    (executableFlagList (extractedConditions R)).length = (countedFlagSets R).card := by
  have hn : (activeFlagSets (extractedConditions R)).Nodup :=
    (nodup_vertexSetsOfCard 20 4).filter _
  calc
    _ = (activeFlagSets (extractedConditions R)).length := by simp [executableFlagList]
    _ = (activeFlagSets (extractedConditions R)).toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _ = (countedFlagSets R).card := congrArg Finset.card (activeFlagSets_toFinset_eq_counted R)

theorem executableFlagList_length_eq_873_of_count (R : SimpleGraph (Fin 16))
    [DecidableRel R.Adj] (hcount : (countedFlagSets R).card = 873) :
    (executableFlagList (extractedConditions R)).length = 873 :=
  (executableFlagList_length_eq_counted R).trans hcount

/-- Use a supplied count of 873 with the already proved list-numbering construction. -/
def countedNumbering937 (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (hcount : (countedFlagSets R).card = 873) :
    ReducedTwentyVariable (extractedConditions R) ≃ Fin 937 :=
  numbering937 (extractedConditions R) (executableFlagList (extractedConditions R))
    (mem_executableFlagList _) (nodup_executableFlagList _)
    (executableFlagList_length_eq_873_of_count R hcount)

theorem countedNumbering937_val (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (hcount : (countedFlagSets R).card = 873) (v : ReducedTwentyVariable (extractedConditions R)) :
    (countedNumbering937 R hcount v).val = (executableTwentyNumbering (extractedConditions R) v).val :=
  numbering937_val _ _ _ _ _ v

/-- Supplied counts allow the same concrete-rear interface with exactly 937 variables. -/
theorem first_twenty_eight_of_counted_937_tokens {p : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (hcomplete16 : RearCatalogueComplete rearCase)
    (hcount : ∀ i : Fin 2, (countedFlagSets (rearCase i)).card = 873)
    (tokens : Fin 2 → List ℤ)
    (hchecked : ∀ i, checkedTwentyTokensB (@extractedConditions (rearCase i) (inferInstance))
      (prunedReducedBlocks (@extractedConditions (rearCase i) (inferInstance)))
      (countedNumbering937 (rearCase i) (hcount i)) (tokens i) = true)
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  apply first_twenty_eight_of_upper_twelve_and_twenty h12
  apply a_twenty_le_of_reduced_cnf_unsat h12 rearCase (fun i => inferInstance) hcomplete16
  intro i hw
  obtain ⟨input, hd, hm⟩ := (checkedTwentyTokensB_iff
    (extractedConditions (rearCase i)) (prunedReducedBlocks (extractedConditions (rearCase i)))
    (countedNumbering937 (rearCase i) (hcount i)) (tokens i)).mp (hchecked i)
  have hv := (forwardMatchingInput_equisatisfiable (extractedConditions (rearCase i))
    (countedNumbering937 (rearCase i) (hcount i)) input
    ((prunedMatchingInput_iff _ _ _).mp hm)).mpr hw
  obtain ⟨raw, hp, hdecoded⟩ := decodeDimacsTokens_success (tokens i) input hd
  exact ((dimacsTokensUnsat_iff (tokens i) raw hp).mp (hunsat i))
    ((decodedDimacsCNF_equisatisfiable raw input hdecoded).mpr hv)

end A403114
