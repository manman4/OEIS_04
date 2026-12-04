import A403114Lean.Paley
import A403114Lean.InputCheck

/-! Two explicit order-sixteen graphs from the stored Ramsey catalogue.
The adjacency data are checked here; catalogue completeness is not assumed
or proved by the concrete checks below.
Source: https://users.cecs.anu.edu.au/~bdm/data/ramsey.html (r44_16.g6).
SHA-256: b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927. -/
namespace A403114

/-- Each natural number records the neighbours by bit position. -/
def rearCaseMasks (k : Fin 2) : Fin 16 → ℕ :=
  if k = 0 then ![3854,51617,27729,38593,13732,21330,57900,47130,42547,14697,53533,29319,20152,35796,40038,26058]
  else ![3854,22857,42633,61447,38368,27344,49970,15412,13907,43365,51605,22179,43418,21420,44138,22108]

private theorem rearCase_symm (k : Fin 2) :
    ∀ v w : Fin 16, (rearCaseMasks k v).testBit w.val = true →
      (rearCaseMasks k w).testBit v.val = true := by
  have h : ∀ k : Fin 2, ∀ v w : Fin 16,
      (rearCaseMasks k v).testBit w.val = true →
        (rearCaseMasks k w).testBit v.val = true := by
    decide +kernel
  exact h k

private theorem rearCase_loopless (k : Fin 2) :
    ∀ v : Fin 16, ¬(rearCaseMasks k v).testBit v.val = true := by
  have h : ∀ k : Fin 2, ∀ v : Fin 16, ¬(rearCaseMasks k v).testBit v.val = true := by
    decide +kernel
  exact h k

def rearCase (k : Fin 2) : SimpleGraph (Fin 16) where
  Adj v w := (rearCaseMasks k v).testBit w.val = true
  symm := rearCase_symm k
  loopless := rearCase_loopless k

instance (k : Fin 2) : DecidableRel (rearCase k).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ = true))

/-- Exhaust all 1820 four-subsets of the first concrete graph. -/
theorem rearCase_zero_no_four : noHomogeneousB (rearCase 0) 4 = true := by
  decide +kernel

/-- Exhaust all 1820 four-subsets of the second concrete graph. -/
theorem rearCase_one_no_four : noHomogeneousB (rearCase 1) 4 = true := by
  decide +kernel

theorem rearCase_no_four (k : Fin 2) : noHomogeneousB (rearCase k) 4 = true := by
  fin_cases k
  · exact rearCase_zero_no_four
  · exact rearCase_one_no_four

theorem rearCase_homogeneous_card_le_three (k : Fin 2) (s : Finset (Fin 16))
    (hs : Homogeneous (rearCase k) (s : Set (Fin 16))) : s.card ≤ 3 := by
  have h := homogeneous_card_lt_of_noHomogeneousB (rearCase k) (rearCase_no_four k) s hs
  omega

/-- The concrete graphs satisfy the predicate used by the rear-catalogue interface. -/
theorem rearCase_no_homogeneous_four (k : Fin 2) (s : Finset (Fin 16)) (hs : s.card = 4) :
    ¬Homogeneous (rearCase k) (s : Set (Fin 16)) := by
  intro hh
  have h := rearCase_homogeneous_card_le_three k s hh
  omega

/-- Specialize the checked-token interface to the two explicit rear graphs. -/
theorem first_twenty_eight_of_concrete_rear_cases {p : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (hcomplete16 : RearCatalogueComplete rearCase)
    (tokens : Fin 2 → List ℤ)
    (hchecked : ∀ i, checkedTwentyTokensB (@extractedConditions (rearCase i) (inferInstance))
      (prunedReducedBlocks (@extractedConditions (rearCase i) (inferInstance)))
      (executableTwentyNumbering (@extractedConditions (rearCase i) (inferInstance))) (tokens i) = true)
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  exact first_twenty_eight_of_checked_tokens R12 D12 parts12 hcomplete12 hchecked12
    rearCase (fun i => inferInstance) hcomplete16 tokens hchecked hunsat

end A403114
