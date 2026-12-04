import A403114Lean.ActiveFiveBlocks

/-! Exact reference checks for decoded CNF inputs. Matching ignores the order
and multiplicity of clauses and literals, and rejects failed decoding. The
reference checker uses finite searches; no concrete external file is checked here. -/
namespace A403114

/-- Literal membership, including signs, is compared exactly. -/
def clauseLiteralsMatchB {α : Type*} [DecidableEq α]
    (cl d : List (SignedLiteral α)) : Bool :=
  decide (cl.toFinset = d.toFinset)

theorem clauseLiteralsMatchB_iff {α : Type*} [DecidableEq α]
    (cl d : List (SignedLiteral α)) :
    clauseLiteralsMatchB cl d = true ↔ ∀ l, l ∈ cl ↔ l ∈ d := by
  simp only [clauseLiteralsMatchB, decide_eq_true_eq, Finset.ext_iff, List.mem_toFinset]

/-- Search both directions, allowing permutations and repetitions. -/
def cnfMatchesB {α : Type*} [DecidableEq α]
    (generated input : List (List (SignedLiteral α))) : Bool :=
  generated.all (fun cl => input.any (fun d => clauseLiteralsMatchB cl d)) &&
    input.all (fun d => generated.any (fun cl => clauseLiteralsMatchB cl d))

theorem cnfMatchesB_iff {α : Type*} [DecidableEq α]
    (generated input : List (List (SignedLiteral α))) :
    cnfMatchesB generated input = true ↔
      (∀ cl ∈ generated, ∃ d ∈ input, ∀ l, l ∈ cl ↔ l ∈ d) ∧
      (∀ d ∈ input, ∃ cl ∈ generated, ∀ l, l ∈ cl ↔ l ∈ d) := by
  simp only [cnfMatchesB, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, clauseLiteralsMatchB_iff]

/-- Compare the supplied typed input with the generated numbered clauses. -/
def matchingTwentyInputB {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (input : List (List (SignedLiteral (Fin n)))) : Bool :=
  cnfMatchesB (numberedClauseList c order e) input

theorem matchingTwentyInputB_iff {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (input : List (List (SignedLiteral (Fin n)))) :
    matchingTwentyInputB c order e input = true ↔ MatchesNumberedTwentyCNF c order e input :=
  cnfMatchesB_iff _ _

/-- A failed token decoder is rejected before the clause comparison. -/
def checkedTwentyTokensB {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (tokens : List ℤ) : Bool :=
  match decodeDimacsTokens n tokens with
  | none => false
  | some input => matchingTwentyInputB c order e input

/-- Acceptance is equivalent to valid decoding and the full matching condition. -/
theorem checkedTwentyTokensB_iff {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (tokens : List ℤ) :
    checkedTwentyTokensB c order e tokens = true ↔
      ∃ input, decodeDimacsTokens n tokens = some input ∧
        MatchesNumberedTwentyCNF c order e input := by
  cases hd : decodeDimacsTokens n tokens with
  | none => simp [checkedTwentyTokensB, hd]
  | some input => simp [checkedTwentyTokensB, hd, matchingTwentyInputB_iff]

/-- A successful typed comparison preserves satisfiability of the reduced conditions. -/
theorem checkedPrunedInput_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n))))
    (hcheck : matchingTwentyInputB c (prunedReducedBlocks c) e input = true) :
    (∃ v : Fin n → Prop, CNFHolds v input) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w :=
  forwardMatchingInput_equisatisfiable c e input
    ((prunedMatchingInput_iff c e input).mp
      ((matchingTwentyInputB_iff c (prunedReducedBlocks c) e input).mp hcheck))

/-- A certified token comparison replaces the separate decoding and matching premises. -/
theorem first_twenty_eight_of_checked_tokens {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (tokens : Fin m → List ℤ)
    (hchecked : ∀ i, checkedTwentyTokensB (@extractedConditions (R16 i) (D16 i))
      (prunedReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (tokens i) = true)
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  classical
  have hex := fun i => (checkedTwentyTokensB_iff (@extractedConditions (R16 i) (D16 i))
    (prunedReducedBlocks (@extractedConditions (R16 i) (D16 i)))
    (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (tokens i)).mp (hchecked i)
  choose input hdecode hmatch using hex
  exact first_twenty_eight_of_pruned_blocks R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 tokens input hdecode hmatch hunsat

end A403114
