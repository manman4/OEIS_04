import A403114Lean.ExecutableFlags

/-! Executable enumeration of all three reduced clause-block families.
The generated clauses characterize the symbolic specification without a
block-coverage assumption. Concrete input matching remains separate. -/
namespace A403114

/-- Five-set blocks use the same fixed-cardinality enumeration as flags. -/
def executableFiveList : List FiveSet20 :=
  (vertexSetsOfCard 20 5).attach.map (fun s =>
    ⟨s.val, (mem_vertexSetsOfCard 20 5 s.val).mp s.property⟩)

theorem mem_executableFiveList (s : FiveSet20) : s ∈ executableFiveList := by
  apply List.mem_map.mpr
  have hm : s.val ∈ vertexSetsOfCard 20 5 := (mem_vertexSetsOfCard 20 5 s.val).mpr s.property
  exact ⟨⟨s.val, hm⟩, by simp, rfl⟩

theorem nodup_executableFiveList : executableFiveList.Nodup := by
  unfold executableFiveList
  apply (nodup_vertexSetsOfCard 20 5).attach.map
  intro x y h
  apply Subtype.ext
  exact congrArg (fun s : FiveSet20 => s.val) h

theorem length_executableFiveList_le : executableFiveList.length ≤ 15504 := by
  calc
    _ = (vertexSetsOfCard 20 5).length := by simp [executableFiveList]
    _ ≤ (20 : ℕ).choose 5 := length_vertexSetsOfCard_le 20 5
    _ = 15504 := by decide

/-- Ordered pairs are retained when their underlying vertex sets are disjoint.
Reversing a pair repeats its exclusion clause but does not change its meaning. -/
def disjointFlagPairs (c : TwentyConditions) : List (ActiveFour c × ActiveFour c) :=
  ((executableFlagList c).flatMap (fun f => (executableFlagList c).map (fun g => (f, g)))).filter
    (fun p => decide (Disjoint p.1.val p.2.val))

theorem mem_disjointFlagPairs (c : TwentyConditions) (p : ActiveFour c × ActiveFour c) :
    p ∈ disjointFlagPairs c ↔ Disjoint p.1.val p.2.val := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro hd
    apply List.mem_filter.mpr
    refine ⟨?_, by simpa using hd⟩
    apply List.mem_flatMap.mpr
    refine ⟨p.1, mem_executableFlagList c p.1, ?_⟩
    exact List.mem_map.mpr ⟨p.2, mem_executableFlagList c p.2, rfl⟩

def executableDisjointPairs (c : TwentyConditions) : List (DisjointActivePair c) :=
  (disjointFlagPairs c).attach.map (fun p =>
    ⟨p.val, (mem_disjointFlagPairs c p.val).mp p.property⟩)

theorem mem_executableDisjointPairs (c : TwentyConditions) (p : DisjointActivePair c) :
    p ∈ executableDisjointPairs c := by
  apply List.mem_map.mpr
  have hm : p.val ∈ disjointFlagPairs c := (mem_disjointFlagPairs c p.val).mpr p.property
  exact ⟨⟨p.val, hm⟩, by simp, rfl⟩

/-- Enumerate flags, five-sets and disjoint-pair blocks, in that order. -/
def executableReducedBlocks (c : TwentyConditions) : List (ReducedBlockIndex c) :=
  (executableFlagList c).map Sum.inl ++
    (executableFiveList.map (fun s => Sum.inr (Sum.inl s)) ++
      (executableDisjointPairs c).map (fun p => Sum.inr (Sum.inr p)))

theorem mem_executableReducedBlocks (c : TwentyConditions) (i : ReducedBlockIndex c) :
    i ∈ executableReducedBlocks c := by
  rcases i with f | s | p
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨f, mem_executableFlagList c f, rfl⟩)
  · apply List.mem_append_right
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s, mem_executableFiveList s, rfl⟩)
  · apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p, mem_executableDisjointPairs c p, rfl⟩

/-- Every symbolic reduced clause is included by the executable generator. -/
def executableReducedClauses (c : TwentyConditions) :
    List (List (SignedLiteral (ReducedTwentyVariable c))) :=
  reducedClauseList c (executableReducedBlocks c)

theorem executableReducedClauses_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) :
    CNFHolds v (executableReducedClauses c) ↔ ReducedTwentyCNFHolds c v :=
  reducedClauseList_iff c _ (mem_executableReducedBlocks c) v

def executableNumberedClauses (c : TwentyConditions) :
    List (List (SignedLiteral (Fin (64 + (executableFlagList c).length)))) :=
  numberedClauseList c (executableReducedBlocks c) (executableTwentyNumbering c)

theorem executableNumberedClauses_iff (c : TwentyConditions)
    (v : Fin (64 + (executableFlagList c).length) → Prop) :
    CNFHolds v (executableNumberedClauses c) ↔
      ReducedTwentyCNFHolds c (v ∘ executableTwentyNumbering c) :=
  numberedClauseList_iff c _ (mem_executableReducedBlocks c) _ v

/-- Fully generated clause blocks connect a matching unsatisfiable token input to the values. -/
theorem first_twenty_eight_of_executable_blocks {p m : ℕ}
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
      (executableReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  apply first_twenty_eight_of_upper_twelve_and_twenty h12
  apply a_twenty_le_of_matching_input_unsat h12 R16 D16 hcomplete16
    (fun i => 64 + (executableFlagList (@extractedConditions (R16 i) (D16 i))).length)
    (fun i => executableReducedBlocks (@extractedConditions (R16 i) (D16 i)))
    (fun i => mem_executableReducedBlocks (@extractedConditions (R16 i) (D16 i)))
    (fun i => executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) input hmatch
  intro i hv
  obtain ⟨raw, hp, hd⟩ := decodeDimacsTokens_success (tokens i) (input i) (hdecode i)
  exact ((dimacsTokensUnsat_iff (tokens i) raw hp).mp (hunsat i))
    ((decodedDimacsCNF_equisatisfiable raw (input i) hd).mpr hv)

end A403114
