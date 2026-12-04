import A403114Lean.PairOrientation

/-! Omit five-set blocks whose fixed edges make homogeneity impossible.
Such blocks contribute no clauses, so the generated clause list is unchanged.
A present condition with no literals produces an empty clause and is retained. -/
namespace A403114

private theorem flatMap_filter_empty {α β : Type*} (xs : List α)
    (p : α → Bool) (f : α → List β)
    (h : ∀ x ∈ xs, p x = false → f x = []) :
    (xs.filter p).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht : ∀ x ∈ xs, p x = false → f x = [] :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases ha : p a with
    | false => simp [ha, h a (by simp) ha, ih ht]
    | true => simp [ha, ih ht]

/-- Only five-sets compatible with the fixed edges can contribute exclusions. -/
def activeFiveList (c : TwentyConditions) : List FiveSet20 :=
  executableFiveList.filter (fun s => (c s.val).isSome)

theorem mem_activeFiveList (c : TwentyConditions) (s : FiveSet20) :
    s ∈ activeFiveList c ↔ (c s.val).isSome = true := by
  simp [activeFiveList, mem_executableFiveList]

theorem length_activeFiveList_le (c : TwentyConditions) : (activeFiveList c).length ≤ 15504 :=
  (List.length_filter_le _ _).trans length_executableFiveList_le

/-- Skipped five-sets contribute empty blocks, so flattening gives exactly the same list. -/
theorem activeFiveBlocks_flatMap (c : TwentyConditions) :
    (activeFiveList c).flatMap (fun s => reducedClauseBlock c (Sum.inr (Sum.inl s))) =
      executableFiveList.flatMap (fun s => reducedClauseBlock c (Sum.inr (Sum.inl s))) := by
  apply flatMap_filter_empty
  intro s _ hs
  cases h : c s.val with
  | none => simp [reducedClauseBlock, h]
  | some ls => simp [h] at hs

/-- Keep all flags and forward pairs, but omit five-set blocks known to be empty. -/
def prunedReducedBlocks (c : TwentyConditions) : List (ReducedBlockIndex c) :=
  (executableFlagList c).map Sum.inl ++
    ((activeFiveList c).map (fun s => Sum.inr (Sum.inl s)) ++
      (forwardDisjointPairs c).map (fun p => Sum.inr (Sum.inr p)))

theorem prunedReducedClauses_eq (c : TwentyConditions) :
    reducedClauseList c (prunedReducedBlocks c) =
      reducedClauseList c (forwardReducedBlocks c) := by
  unfold reducedClauseList prunedReducedBlocks forwardReducedBlocks
  simp only [List.flatMap_append, List.flatMap_map]
  rw [activeFiveBlocks_flatMap]

theorem prunedReducedClauses_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) :
    CNFHolds v (reducedClauseList c (prunedReducedBlocks c)) ↔ ReducedTwentyCNFHolds c v := by
  rw [prunedReducedClauses_eq]
  exact forwardReducedClauses_iff c v

/-- The equality is preserved by every bijective variable numbering. -/
theorem prunedNumberedClauses_eq {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) :
    numberedClauseList c (prunedReducedBlocks c) e =
      numberedClauseList c (forwardReducedBlocks c) e := by
  unfold numberedClauseList
  rw [prunedReducedClauses_eq]

theorem prunedMatchingInput_iff {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n)))) :
    MatchesNumberedTwentyCNF c (prunedReducedBlocks c) e input ↔
      MatchesNumberedTwentyCNF c (forwardReducedBlocks c) e input := by
  unfold MatchesNumberedTwentyCNF
  rw [prunedNumberedClauses_eq]

/-- Omitting empty five-set blocks preserves the connection to all reported values. -/
theorem first_twenty_eight_of_pruned_blocks {p m : ℕ}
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
      (prunedReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  apply first_twenty_eight_of_forward_pairs R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 tokens input hdecode
  · intro i
    exact (prunedMatchingInput_iff (@extractedConditions (R16 i) (D16 i))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (input i)).mp (hmatch i)
  · exact hunsat

end A403114
