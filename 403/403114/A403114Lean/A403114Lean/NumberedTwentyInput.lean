import A403114Lean.FlatTwentyCNF

/-! Connect typed CNF input to the reduced graph conditions, allowing clause and
literal permutations and repetitions. Concrete file parsing, variable numbering
and the matching of the actual data remain explicit verification obligations. -/
namespace A403114

/-- Compare generated and supplied clauses in both directions by literal membership. -/
def MatchesNumberedTwentyCNF {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (input : List (List (SignedLiteral (Fin n)))) : Prop :=
  (∀ cl ∈ numberedClauseList c order e, ∃ d ∈ input, ∀ l, l ∈ cl ↔ l ∈ d) ∧
  (∀ d ∈ input, ∃ cl ∈ numberedClauseList c order e, ∀ l, l ∈ cl ↔ l ∈ d)

/-- A checked input represents exactly the intended symbolic conditions. -/
theorem matchingTwentyCNF_iff {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (hcover : ∀ i, i ∈ order)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n))))
    (hmatch : MatchesNumberedTwentyCNF c order e input) (v : Fin n → Prop) :
    CNFHolds v input ↔ ReducedTwentyCNFHolds c (v ∘ e) :=
  (cnfHolds_congr_literal_sets v (numberedClauseList c order e) input hmatch.1 hmatch.2).symm.trans
    (numberedClauseList_iff c order hcover e v)

/-- Input matching and bijective numbering preserve the existence of a model. -/
theorem matchingTwentyCNF_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (hcover : ∀ i, i ∈ order)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n))))
    (hmatch : MatchesNumberedTwentyCNF c order e input) :
    (∃ v : Fin n → Prop, CNFHolds v input) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ e, (matchingTwentyCNF_iff c order hcover e input hmatch v).mp hv⟩
  · intro hw
    obtain ⟨v, hv⟩ := (numberedClauseList_equisatisfiable c order hcover e).mpr hw
    exact ⟨v, (cnfHolds_congr_literal_sets v (numberedClauseList c order e) input
      hmatch.1 hmatch.2).mp hv⟩

/-- A matching unsatisfiable input suffices for the order-twenty upper bound. -/
theorem a_twenty_le_of_matching_input_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (D : ∀ i, DecidableRel (R i).Adj)
    (hcomplete : RearCatalogueComplete R) (n : Fin m → ℕ)
    (order : ∀ i, List (ReducedBlockIndex (@extractedConditions (R i) (D i))))
    (hcover : ∀ i k, k ∈ order i)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R i) (D i)) ≃ Fin (n i))
    (input : ∀ i, List (List (SignedLiteral (Fin (n i)))))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R i) (D i))
      (order i) (e i) (input i))
    (hunsat : ∀ i, ¬∃ v : Fin (n i) → Prop, CNFHolds v (input i)) : a 20 ≤ 6 := by
  apply a_twenty_le_of_reduced_cnf_unsat h12 R D hcomplete
  intro i hw
  exact hunsat i ((matchingTwentyCNF_equisatisfiable _ (order i) (hcover i) (e i)
    (input i) (hmatch i)).mpr hw)

/-- Canonical block lists discharge coverage; the concrete data obligations stay explicit. -/
theorem first_twenty_eight_of_canonical_matching_input {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16) (n : Fin m → ℕ)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R16 i) (D16 i)) ≃ Fin (n i))
    (input : ∀ i, List (List (SignedLiteral (Fin (n i)))))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (allReducedBlocks (@extractedConditions (R16 i) (D16 i))) (e i) (input i))
    (hunsat : ∀ i, ¬∃ v : Fin (n i) → Prop, CNFHolds v (input i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  exact first_twenty_eight_of_upper_twelve_and_twenty h12
    (a_twenty_le_of_matching_input_unsat h12 R16 D16 hcomplete16 n
      (fun i => allReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (fun i => mem_allReducedBlocks (@extractedConditions (R16 i) (D16 i))) e input hmatch hunsat)

end A403114
