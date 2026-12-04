import A403114Lean.ReducedTwentyCNF
import A403114Lean.ClauseRenaming
import Mathlib.Data.Fintype.Powerset

/-! Assemble the reduced order-twenty clauses into finite lists and reindex variables.
Coverage of supplied block lists and concrete numbering are explicit interfaces.
A canonical finite enumeration is also supplied without a coverage premise. -/
namespace A403114

abbrev FiveSet20 := {s : Finset (Fin 20) // s.card = 5}
abbrev DisjointActivePair (c : TwentyConditions) :=
  {p : ActiveFour c × ActiveFour c // Disjoint p.1.val p.2.val}
abbrev ReducedBlockIndex (c : TwentyConditions) :=
  ActiveFour c ⊕ (FiveSet20 ⊕ DisjointActivePair c)

/-- Every block contributes ordinary lists of signed-literal clauses. -/
def reducedClauseBlock (c : TwentyConditions) : ReducedBlockIndex c →
    List (List (SignedLiteral (ReducedTwentyVariable c)))
  | Sum.inl f => match c f.val with
    | none => [[]]
    | some ls => conjunctionClauses (Sum.inr f)
        (ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c)))
  | Sum.inr (Sum.inl q) => match c q.val with
    | none => []
    | some ls => [((ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c))).map
        negateLiteral)]
  | Sum.inr (Sum.inr p) => [[(Sum.inr p.val.1, false), (Sum.inr p.val.2, false)]]

/-- Conjoining all three families gives exactly the reduced specification. -/
theorem reducedClauseBlocks_iff (c : TwentyConditions) (v : ReducedTwentyVariable c → Prop) :
    (∀ i : ReducedBlockIndex c, CNFHolds v (reducedClauseBlock c i)) ↔
      ReducedTwentyCNFHolds c v := by
  have hsingle (cl : List (SignedLiteral (ReducedTwentyVariable c))) :
      CNFHolds v [cl] ↔ ClauseHolds v cl := by
    simp only [CNFHolds, List.mem_singleton, forall_eq]
  have hfour (f : ActiveFour c) :
      CNFHolds v (reducedClauseBlock c (Sum.inl f)) ↔ reducedFourFlagHolds c v f := by
    cases h : c f.val with
    | none => simp [reducedClauseBlock, h, reducedFourFlagHolds, CNFHolds, ClauseHolds]
    | some ls => simp only [reducedClauseBlock, reducedFourFlagHolds, h]
  have hfive (q : FiveSet20) :
      CNFHolds v (reducedClauseBlock c (Sum.inr (Sum.inl q))) ↔
        (match c q.val with
        | none => True
        | some ls => ClauseHolds v
            ((ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c))).map
              negateLiteral)) := by
    cases h : c q.val with
    | none => simp [reducedClauseBlock, h, CNFHolds]
    | some ls => simp only [reducedClauseBlock, h, hsingle]
  have hpair (p : DisjointActivePair c) :
      CNFHolds v (reducedClauseBlock c (Sum.inr (Sum.inr p))) ↔
        ClauseHolds v [(Sum.inr p.val.1, false), (Sum.inr p.val.2, false)] := hsingle _
  constructor
  · intro h
    exact ⟨fun f => (hfour f).mp (h (Sum.inl f)),
      fun s hs => (hfive ⟨s, hs⟩).mp (h (Sum.inr (Sum.inl ⟨s, hs⟩))),
      fun f g hd => (hpair ⟨(f, g), hd⟩).mp (h (Sum.inr (Sum.inr ⟨(f, g), hd⟩)))⟩
  · rintro ⟨h4, h5, hp⟩ i
    rcases i with f | q | p
    · exact (hfour f).mpr (h4 f)
    · exact (hfive q).mpr (h5 q.val q.property)
    · exact (hpair p).mpr (hp p.val.1 p.val.2 p.property)

/-- A complete list of indices may have any order and may contain repetitions. -/
theorem cnfHolds_indexed_blocks {α ι : Type*} (v : α → Prop)
    (block : ι → List (List (SignedLiteral α))) (order : List ι)
    (hcover : ∀ i, i ∈ order) :
    CNFHolds v (order.flatMap block) ↔ ∀ i, CNFHolds v (block i) := by
  constructor
  · intro h i cl hc
    exact h cl (List.mem_flatMap.mpr ⟨i, hcover i, hc⟩)
  · intro h cl hc
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    exact h i cl hi

def reducedClauseList (c : TwentyConditions) (order : List (ReducedBlockIndex c)) :
    List (List (SignedLiteral (ReducedTwentyVariable c))) := order.flatMap (reducedClauseBlock c)

theorem reducedClauseList_iff (c : TwentyConditions) (order : List (ReducedBlockIndex c))
    (hcover : ∀ i, i ∈ order) (v : ReducedTwentyVariable c → Prop) :
    CNFHolds v (reducedClauseList c order) ↔ ReducedTwentyCNFHolds c v :=
  (cnfHolds_indexed_blocks v (reducedClauseBlock c) order hcover).trans (reducedClauseBlocks_iff c v)

private noncomputable def reducedBlocksFintype (c : TwentyConditions) :
    Fintype (ReducedBlockIndex c) := by
  classical
  unfold ReducedBlockIndex DisjointActivePair FiveSet20 ActiveFour
  infer_instance

/-- A finite reference enumeration, independent of any external file or generator. -/
noncomputable def allReducedBlocks (c : TwentyConditions) : List (ReducedBlockIndex c) := by
  classical
  letI := reducedBlocksFintype c
  exact Finset.univ.toList

theorem mem_allReducedBlocks (c : TwentyConditions) (i : ReducedBlockIndex c) :
    i ∈ allReducedBlocks c := by
  classical
  letI := reducedBlocksFintype c
  change i ∈ (Finset.univ : Finset (ReducedBlockIndex c)).toList
  exact Finset.mem_toList.mpr (Finset.mem_univ i)

theorem canonicalReducedClauseList_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) :
    CNFHolds v (reducedClauseList c (allReducedBlocks c)) ↔ ReducedTwentyCNFHolds c v :=
  reducedClauseList_iff c _ (mem_allReducedBlocks c) v

/-- Relabel the symbolic variables by an explicitly supplied finite numbering. -/
def numberedClauseList {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n) :
    List (List (SignedLiteral (Fin n))) :=
  (reducedClauseList c order).map (fun cl => cl.map (mapLiteral e))

theorem numberedClauseList_iff {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (hcover : ∀ i, i ∈ order)
    (e : ReducedTwentyVariable c ≃ Fin n) (v : Fin n → Prop) :
    CNFHolds v (numberedClauseList c order e) ↔ ReducedTwentyCNFHolds c (v ∘ e) :=
  (cnfHolds_map v e _).trans (reducedClauseList_iff c order hcover (v ∘ e))

theorem numberedClauseList_equisatisfiable {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (hcover : ∀ i, i ∈ order)
    (e : ReducedTwentyVariable c ≃ Fin n) :
    (∃ v : Fin n → Prop, CNFHolds v (numberedClauseList c order e)) ↔
      ∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w := by
  exact (cnf_equisatisfiable_of_equiv e (reducedClauseList c order)).trans
    (exists_congr (fun w => reducedClauseList_iff c order hcover w))

/-- The variable count consists of 64 cross edges and the active four-set flags. -/
theorem reduced_variable_count (c : TwentyConditions) [Fintype (ActiveFour c)] :
    Fintype.card (ReducedTwentyVariable c) = 64 + Fintype.card (ActiveFour c) := by
  rw [Fintype.card_sum, cross_positions_card]

/-- Unsatisfiability can be supplied for the numbered list rather than for the symbolic formula. -/
theorem a_twenty_le_of_numbered_cnf_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (D : ∀ i, DecidableRel (R i).Adj)
    (hcomplete : RearCatalogueComplete R) (n : Fin m → ℕ)
    (order : ∀ i, List (ReducedBlockIndex (@extractedConditions (R i) (D i))))
    (hcover : ∀ i k, k ∈ order i)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R i) (D i)) ≃ Fin (n i))
    (hunsat : ∀ i, ¬∃ v : Fin (n i) → Prop,
      CNFHolds v (numberedClauseList (@extractedConditions (R i) (D i)) (order i) (e i))) :
    a 20 ≤ 6 := by
  apply a_twenty_le_of_reduced_cnf_unsat h12 R D hcomplete
  intro i hw
  exact hunsat i ((numberedClauseList_equisatisfiable _ (order i) (hcover i) (e i)).mpr hw)

/-- Complete lists, numbering and external unsatisfiability connect to the reported data. -/
theorem first_twenty_eight_of_numbered_cnf_unsat {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16) (n : Fin m → ℕ)
    (order : ∀ i, List (ReducedBlockIndex (@extractedConditions (R16 i) (D16 i))))
    (hcover : ∀ i k, k ∈ order i)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R16 i) (D16 i)) ≃ Fin (n i))
    (hunsat : ∀ i, ¬∃ v : Fin (n i) → Prop,
      CNFHolds v (numberedClauseList (@extractedConditions (R16 i) (D16 i)) (order i) (e i))) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  apply first_twenty_eight_of_reduced_cnf_unsat R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16
  intro i hw
  exact hunsat i ((numberedClauseList_equisatisfiable _ (order i) (hcover i) (e i)).mpr hw)

end A403114
