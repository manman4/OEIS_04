import A403114Lean.ExecutableBlocks

/-! Keep one orientation of each disjoint flag pair. Swapping the two
negative literals preserves the clause, so the reduced CNF is unchanged. -/
namespace A403114

/-- Compare flags by their positions in the complete generated list. -/
def flagIndex (c : TwentyConditions) (f : ActiveFour c) : ℕ :=
  (completeListEquivFin (executableFlagList c) (mem_executableFlagList c)
    (nodup_executableFlagList c) f).val

theorem flagIndex_injective (c : TwentyConditions) : Function.Injective (flagIndex c) := by
  intro f g h
  apply (completeListEquivFin (executableFlagList c) (mem_executableFlagList c)
    (nodup_executableFlagList c)).injective
  exact Fin.ext h

theorem activeFour_ne_of_disjoint (c : TwentyConditions) (f g : ActiveFour c)
    (hd : Disjoint f.val g.val) : f ≠ g := by
  intro h
  subst g
  have hc : 0 < f.val.card := by rw [f.property.1]; decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
  exact Finset.disjoint_left.mp hd hv hv

def swapActivePair {c : TwentyConditions} (p : DisjointActivePair c) : DisjointActivePair c :=
  ⟨(p.val.2, p.val.1), p.property.symm⟩

def forwardDisjointPairs (c : TwentyConditions) : List (DisjointActivePair c) :=
  (executableDisjointPairs c).filter (fun p => decide (flagIndex c p.val.1 < flagIndex c p.val.2))

theorem mem_forwardDisjointPairs (c : TwentyConditions) (p : DisjointActivePair c) :
    p ∈ forwardDisjointPairs c ↔ flagIndex c p.val.1 < flagIndex c p.val.2 := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨mem_executableDisjointPairs c p, by simpa using h⟩

/-- Every disjoint pair has a retained orientation. -/
theorem disjoint_pair_orientation (c : TwentyConditions) (p : DisjointActivePair c) :
    p ∈ forwardDisjointPairs c ∨ swapActivePair p ∈ forwardDisjointPairs c := by
  have hn : flagIndex c p.val.1 ≠ flagIndex c p.val.2 :=
    fun h => activeFour_ne_of_disjoint c p.val.1 p.val.2 p.property ((flagIndex_injective c) h)
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inl ((mem_forwardDisjointPairs c p).mpr h)
  · exact Or.inr ((mem_forwardDisjointPairs c (swapActivePair p)).mpr h)

/-- The two orientations cannot both survive. -/
theorem not_both_pair_orientations (c : TwentyConditions) (p : DisjointActivePair c) :
    ¬(p ∈ forwardDisjointPairs c ∧ swapActivePair p ∈ forwardDisjointPairs c) := by
  rintro ⟨h, hs⟩
  have h1 := (mem_forwardDisjointPairs c p).mp h
  have h2 := (mem_forwardDisjointPairs c (swapActivePair p)).mp hs
  exact Nat.lt_asymm h1 h2

theorem reducedPairBlock_swap_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) (p : DisjointActivePair c) :
    CNFHolds v (reducedClauseBlock c (Sum.inr (Sum.inr (swapActivePair p)))) ↔
      CNFHolds v (reducedClauseBlock c (Sum.inr (Sum.inr p))) := by
  simp only [reducedClauseBlock, swapActivePair, CNFHolds, List.mem_singleton,
    forall_eq, clauseHolds_exclusion]
  exact not_congr and_comm

/-- Flags and five-sets are unchanged; only one orientation of each pair is kept. -/
def forwardReducedBlocks (c : TwentyConditions) : List (ReducedBlockIndex c) :=
  (executableFlagList c).map Sum.inl ++
    (executableFiveList.map (fun s => Sum.inr (Sum.inl s)) ++
      (forwardDisjointPairs c).map (fun p => Sum.inr (Sum.inr p)))

theorem forwardReducedClauses_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) :
    CNFHolds v (reducedClauseList c (forwardReducedBlocks c)) ↔ ReducedTwentyCNFHolds c v := by
  constructor
  · intro h
    have hb (i : ReducedBlockIndex c) (hi : i ∈ forwardReducedBlocks c) :
        CNFHolds v (reducedClauseBlock c i) := by
      intro cl hc
      exact h cl (List.mem_flatMap.mpr ⟨i, hi, hc⟩)
    apply (reducedClauseBlocks_iff c v).mp
    intro i
    rcases i with f | s | p
    · apply hb
      exact List.mem_append_left _ (List.mem_map.mpr ⟨f, mem_executableFlagList c f, rfl⟩)
    · apply hb
      apply List.mem_append_right
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s, mem_executableFiveList s, rfl⟩)
    · have hpair (q : DisjointActivePair c) (hq : q ∈ forwardDisjointPairs c) :
          CNFHolds v (reducedClauseBlock c (Sum.inr (Sum.inr q))) := by
        apply hb
        apply List.mem_append_right
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      rcases disjoint_pair_orientation c p with hp | hp
      · exact hpair p hp
      · exact (reducedPairBlock_swap_iff c v p).mp (hpair (swapActivePair p) hp)
  · intro h cl hc
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    exact (reducedClauseBlocks_iff c v).mpr h i cl hi

theorem forwardNumberedClauses_iff {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (v : Fin n → Prop) :
    CNFHolds v (numberedClauseList c (forwardReducedBlocks c) e) ↔
      ReducedTwentyCNFHolds c (v ∘ e) :=
  (cnfHolds_map v e _).trans (forwardReducedClauses_iff c (v ∘ e))

theorem forwardNumberedClauses_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) :
    (∃ v : Fin n → Prop, CNFHolds v (numberedClauseList c (forwardReducedBlocks c) e)) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w :=
  (cnf_equisatisfiable_of_equiv e (reducedClauseList c (forwardReducedBlocks c))).trans
    (exists_congr (fun w => forwardReducedClauses_iff c w))

theorem forwardMatchingInput_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n))))
    (hmatch : MatchesNumberedTwentyCNF c (forwardReducedBlocks c) e input) :
    (∃ v : Fin n → Prop, CNFHolds v input) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w :=
  (exists_congr (fun v => (cnfHolds_congr_literal_sets v
    (numberedClauseList c (forwardReducedBlocks c) e) input hmatch.1 hmatch.2).symm)).trans
      (forwardNumberedClauses_equisatisfiable c e)

/-- Omitting reversed pairs preserves the token-input connection to all reported values. -/
theorem first_twenty_eight_of_forward_pairs {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (tokens : Fin m → List ℤ)
    (input : ∀ i, List (List (SignedLiteral
      (Fin (64 + (executableFlagList (@extractedConditions (R16 i) (D16 i))).length)))))
    (hdecode : ∀ i, decodeDimacsTokens
      (64 + (executableFlagList (@extractedConditions (R16 i) (D16 i))).length)
      (tokens i) = some (input i))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (forwardReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  apply first_twenty_eight_of_upper_twelve_and_twenty h12
  apply a_twenty_le_of_reduced_cnf_unsat h12 R16 D16 hcomplete16
  intro i hw
  have hv := (forwardMatchingInput_equisatisfiable
    (@extractedConditions (R16 i) (D16 i))
    (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i)))
    (input i) (hmatch i)).mpr hw
  obtain ⟨raw, hp, hd⟩ := decodeDimacsTokens_success (tokens i) (input i) (hdecode i)
  exact ((dimacsTokensUnsat_iff (tokens i) raw hp).mp (hunsat i))
    ((decodedDimacsCNF_equisatisfiable raw (input i) hd).mpr hv)

end A403114
