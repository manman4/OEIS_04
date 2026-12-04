import A403114Lean.SortedInputCheck
import A403114Lean.RearCases

/-! Cache the numbered flag variables before constructing clauses. A complete
flag list may use any order. The cached generator is proved equal to an ordinary
numbered block list and therefore has the same reduced graph specification. -/
namespace A403114

def suppliedOrderedPairs (c : TwentyConditions) (flags : List (ActiveFour c)) :
    List (DisjointActivePair c) :=
  flags.flatMap (fun f => flags.flatMap (fun g =>
    if h : Disjoint f.val g.val then [⟨(f, g), h⟩] else []))

theorem mem_suppliedOrderedPairs (c : TwentyConditions) (flags : List (ActiveFour c))
    (hcover : ∀ f, f ∈ flags) (p : DisjointActivePair c) :
    p ∈ suppliedOrderedPairs c flags := by
  apply List.mem_flatMap.mpr
  refine ⟨p.val.1, hcover _, List.mem_flatMap.mpr ?_⟩
  refine ⟨p.val.2, hcover _, ?_⟩
  simp only [dif_pos p.property, List.mem_singleton]

def suppliedAllBlocks (c : TwentyConditions) (flags : List (ActiveFour c)) :
    List (ReducedBlockIndex c) :=
  flags.map Sum.inl ++ (executableFiveList.map (fun q => Sum.inr (Sum.inl q)) ++
    (suppliedOrderedPairs c flags).map (fun p => Sum.inr (Sum.inr p)))

theorem mem_suppliedAllBlocks (c : TwentyConditions) (flags : List (ActiveFour c))
    (hcover : ∀ f, f ∈ flags) (i : ReducedBlockIndex c) : i ∈ suppliedAllBlocks c flags := by
  rcases i with f | q | p
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨f, hcover f, rfl⟩)
  · apply List.mem_append_right
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, mem_executableFiveList q, rfl⟩)
  · apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p, mem_suppliedOrderedPairs c flags hcover p, rfl⟩

/-- Pair each flag with its assigned variable number, computing that number once. -/
def numberedFlagCache {n : ℕ} (c : TwentyConditions) (flags : List (ActiveFour c))
    (e : ReducedTwentyVariable c ≃ Fin n) : List (ActiveFour c × Fin n) :=
  flags.map (fun f => (f, e (Sum.inr f)))

/-- Construct a four-set block using its already computed variable number. -/
def cachedFourBlock {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (f : ActiveFour c) (y : Fin n) :
    List (List (SignedLiteral (Fin n))) :=
  match c f.val with
  | none => [[]]
  | some ls => conjunctionClauses y (ls.map (mapLiteral (fun x => e (Sum.inl x))))

private theorem map_conjunctionClauses {α β : Type*} (f : α → β) (y : α)
    (ls : List (SignedLiteral α)) :
    (conjunctionClauses y ls).map (fun cl => cl.map (mapLiteral f)) =
      conjunctionClauses (f y) (ls.map (mapLiteral f)) := by
  simp [conjunctionClauses, List.map_map, mapLiteral, negateLiteral, Function.comp_def]

theorem cachedFourBlock_eq {n : ℕ} (c : TwentyConditions)
    (e : ReducedTwentyVariable c ≃ Fin n) (f : ActiveFour c) :
    cachedFourBlock c e f (e (Sum.inr f)) =
      (reducedClauseBlock c (Sum.inl f)).map (fun cl => cl.map (mapLiteral e)) := by
  cases h : c f.val with
  | none => simp [cachedFourBlock, reducedClauseBlock, h]
  | some ls =>
    simp [cachedFourBlock, reducedClauseBlock, h, map_conjunctionClauses,
      List.map_map, mapLiteral, Function.comp_def]
    rfl

/-- All ordered disjoint pairs are retained; repeated exclusion clauses are harmless. -/
def cachedNumberedClauses {n : ℕ} (c : TwentyConditions) (flags : List (ActiveFour c))
    (e : ReducedTwentyVariable c ≃ Fin n) : List (List (SignedLiteral (Fin n))) :=
  let cache := numberedFlagCache c flags e
  cache.flatMap (fun p => cachedFourBlock c e p.1 p.2) ++
    (executableFiveList.flatMap (fun q =>
      (reducedClauseBlock c (Sum.inr (Sum.inl q))).map (fun cl => cl.map (mapLiteral e))) ++
      cache.flatMap (fun p => cache.flatMap (fun q =>
        if Disjoint p.1.val q.1.val then [[(p.2, false), (q.2, false)]] else [])))

/-- Cached generation is an equality of clause lists, before semantic interpretation. -/
theorem cachedNumberedClauses_eq {n : ℕ} (c : TwentyConditions)
    (flags : List (ActiveFour c)) (e : ReducedTwentyVariable c ≃ Fin n) :
    cachedNumberedClauses c flags e = numberedClauseList c (suppliedAllBlocks c flags) e := by
  simp only [cachedNumberedClauses, numberedFlagCache, numberedClauseList, reducedClauseList,
    suppliedAllBlocks, suppliedOrderedPairs, List.flatMap_append, List.flatMap_map,
    List.map_append, List.map_flatMap, List.flatMap_assoc]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro f _
    exact cachedFourBlock_eq c e f
  · apply congrArg₂ List.append
    · rfl
    apply List.flatMap_congr
    intro f _
    apply List.flatMap_congr
    intro g _
    split_ifs <;> simp [reducedClauseBlock, mapLiteral]

/-- A complete flag order gives exactly the existing mathematical CNF specification. -/
theorem cachedNumberedClauses_iff {n : ℕ} (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags)
    (e : ReducedTwentyVariable c ≃ Fin n) (v : Fin n → Prop) :
    CNFHolds v (cachedNumberedClauses c flags e) ↔ ReducedTwentyCNFHolds c (v ∘ e) := by
  rw [cachedNumberedClauses_eq]
  exact numberedClauseList_iff c _ (mem_suppliedAllBlocks c flags hcover) e v

/-- Lexicographic order of the ascending vertex lists, matching combination order. -/
def lexicographicFlagList (c : TwentyConditions) : List (ActiveFour c) :=
  (executableFlagList c).mergeSort (fun f g => decide (f.val.sort ≤ g.val.sort))

theorem mem_lexicographicFlagList (c : TwentyConditions) (f : ActiveFour c) :
    f ∈ lexicographicFlagList c :=
  List.mem_mergeSort.mpr (mem_executableFlagList c f)

theorem nodup_lexicographicFlagList (c : TwentyConditions) :
    (lexicographicFlagList c).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_executableFlagList c)

def lexicographicNumbering (c : TwentyConditions) :
    ReducedTwentyVariable c ≃ Fin (64 + (lexicographicFlagList c).length) :=
  sequentialTwentyNumbering c (lexicographicFlagList c)
    (mem_lexicographicFlagList c) (nodup_lexicographicFlagList c)

/-- A successful exact comparison transfers models of the actual input to the specification. -/
theorem cachedMatchingInput_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags)
    (e : ReducedTwentyVariable c ≃ Fin n) (input : List (List (SignedLiteral (Fin n))))
    (hmatch : sortedCnfMatchesB (cachedNumberedClauses c flags e) input = true) :
    (∃ v : Fin n → Prop, CNFHolds v input) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w := by
  have hm := (cnfMatchesB_iff _ _).mp ((sortedCnfMatchesB_iff _ _).mp hmatch)
  have hv (v : Fin n → Prop) : CNFHolds v input ↔ ReducedTwentyCNFHolds c (v ∘ e) :=
    (cnfHolds_congr_literal_sets v _ _ hm.1 hm.2).symm.trans
      (cachedNumberedClauses_iff c flags hcover e v)
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v ∘ e, (hv v).mp h⟩
  · rintro ⟨w, h⟩
    refine ⟨w ∘ e.symm, (hv _).mpr ?_⟩
    simpa [Function.comp_def] using h

/-- Input equality and input unsatisfiability connect the cached generator to a(20). -/
theorem a_twenty_le_of_cached_input_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (D : ∀ i, DecidableRel (R i).Adj)
    (hcomplete : RearCatalogueComplete R) (n : Fin m → ℕ)
    (flags : ∀ i, List (ActiveFour (@extractedConditions (R i) (D i))))
    (hcover : ∀ i f, f ∈ flags i)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R i) (D i)) ≃ Fin (n i))
    (input : ∀ i, List (List (SignedLiteral (Fin (n i)))))
    (hmatch : ∀ i, sortedCnfMatchesB
      (cachedNumberedClauses (@extractedConditions (R i) (D i)) (flags i) (e i)) (input i) = true)
    (hunsat : ∀ i, ¬∃ v : Fin (n i) → Prop, CNFHolds v (input i)) : a 20 ≤ 6 := by
  apply a_twenty_le_of_reduced_cnf_unsat h12 R D hcomplete
  intro i hw
  exact hunsat i ((cachedMatchingInput_equisatisfiable _ (flags i) (hcover i)
    (e i) (input i) (hmatch i)).mpr hw)

/-- The concrete, internally constructed numbering connects checked inputs to all 28 terms.
Numerical input equality, unsatisfiability and catalogue completeness remain premises. -/
theorem first_twenty_eight_of_lexicographic_cached_input
    (h12 : a 12 ≤ 4) (hcomplete16 : RearCatalogueComplete rearCase)
    (input : ∀ i : Fin 2, List (List (SignedLiteral
      (Fin (64 + (lexicographicFlagList (extractedConditions (rearCase i))).length)))))
    (hmatch : ∀ i, sortedCnfMatchesB
      (cachedNumberedClauses (extractedConditions (rearCase i))
        (lexicographicFlagList (extractedConditions (rearCase i)))
        (lexicographicNumbering (extractedConditions (rearCase i)))) (input i) = true)
    (hunsat : ∀ i, ¬∃ v : Fin (64 +
        (lexicographicFlagList (extractedConditions (rearCase i))).length) → Prop,
      CNFHolds v (input i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  apply first_twenty_eight_of_upper_twelve_and_twenty h12
  exact a_twenty_le_of_cached_input_unsat h12 rearCase (fun _ => inferInstance) hcomplete16
    (fun i => 64 + (lexicographicFlagList (extractedConditions (rearCase i))).length)
    (fun i => lexicographicFlagList (extractedConditions (rearCase i)))
    (fun i => mem_lexicographicFlagList (extractedConditions (rearCase i)))
    (fun i => lexicographicNumbering (extractedConditions (rearCase i))) input hmatch hunsat

end A403114
