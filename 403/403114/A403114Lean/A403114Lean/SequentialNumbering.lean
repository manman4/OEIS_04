import A403114Lean.DimacsTokens
import Mathlib.Data.List.Nodup

/-! Construct the numbering with cross edges first and active four-set flags next.
The supplied flag list must be complete and duplicate-free. A canonical finite
reference list is available, but concrete catalogue lists are not instantiated. -/
namespace A403114

instance activeFourDecidableEq (c : TwentyConditions) : DecidableEq (ActiveFour c) := by
  unfold ActiveFour
  infer_instance

/-- A complete duplicate-free list supplies its own bijection with positions. -/
def completeListEquivFin {α : Type*} [DecidableEq α] (xs : List α)
    (hcover : ∀ a, a ∈ xs) (hnd : xs.Nodup) : α ≃ Fin xs.length where
  toFun a := ⟨xs.idxOf a, List.idxOf_lt_length_of_mem (hcover a)⟩
  invFun i := xs.get i
  left_inv a := List.idxOf_get _
  right_inv i := by
    apply Fin.ext
    exact List.get_idxOf hnd i

/-- Cross variables have the first 64 positions; flags follow in list order. -/
def sequentialTwentyNumbering (c : TwentyConditions) (flags : List (ActiveFour c))
    (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup) :
    ReducedTwentyVariable c ≃ Fin (64 + flags.length) :=
  (Equiv.sumCongr (finProdFinEquiv : CrossPosition ≃ Fin 64)
    (completeListEquivFin flags hcover hnd)).trans finSumFinEquiv

theorem sequentialTwentyNumbering_cross_val (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup)
    (i : Fin 4) (j : Fin 16) :
    (sequentialTwentyNumbering c flags hcover hnd (Sum.inl (i, j))).val = i.val * 16 + j.val := by
  change ((finSumFinEquiv : Fin 64 ⊕ Fin flags.length ≃ Fin (64 + flags.length))
    (Sum.inl ((finProdFinEquiv : CrossPosition ≃ Fin 64) (i, j)))).val = _
  rw [finSumFinEquiv_apply_left]
  change j.val + 16 * i.val = i.val * 16 + j.val
  omega

theorem sequentialTwentyNumbering_flag_val (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup)
    (f : ActiveFour c) :
    (sequentialTwentyNumbering c flags hcover hnd (Sum.inr f)).val = 64 + flags.idxOf f := by
  change ((finSumFinEquiv : Fin 64 ⊕ Fin flags.length ≃ Fin (64 + flags.length))
    (Sum.inr (completeListEquivFin flags hcover hnd f))).val = _
  rw [finSumFinEquiv_apply_right]
  rfl

theorem sequentialTwentyNumbering_flag_position (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup)
    (k : Fin flags.length) :
    (sequentialTwentyNumbering c flags hcover hnd (Sum.inr (flags.get k))).val = 64 + k.val := by
  rw [sequentialTwentyNumbering_flag_val, List.get_idxOf hnd k]

/-- The one-based signed integer code for a cross edge. -/
theorem sequential_cross_dimacs_code (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup)
    (i : Fin 4) (j : Fin 16) (b : Bool) :
    encodeDimacsLiteral (sequentialTwentyNumbering c flags hcover hnd (Sum.inl (i, j)), b) =
      if b then ((i.val * 16 + j.val + 1 : ℕ) : ℤ)
      else -((i.val * 16 + j.val + 1 : ℕ) : ℤ) := by
  simp only [encodeDimacsLiteral, sequentialTwentyNumbering_cross_val]

/-- The first flag has DIMACS variable number 65. -/
theorem sequential_flag_dimacs_code (c : TwentyConditions)
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup)
    (k : Fin flags.length) (b : Bool) :
    encodeDimacsLiteral
      (sequentialTwentyNumbering c flags hcover hnd (Sum.inr (flags.get k)), b) =
      if b then ((65 + k.val : ℕ) : ℤ) else -((65 + k.val : ℕ) : ℤ) := by
  have he : 64 + k.val + 1 = 65 + k.val := by omega
  simp only [encodeDimacsLiteral, sequentialTwentyNumbering_flag_position, he]

theorem activeFour_card_of_complete_list (c : TwentyConditions) [Fintype (ActiveFour c)]
    (flags : List (ActiveFour c)) (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup) :
    Fintype.card (ActiveFour c) = flags.length :=
  (Fintype.card_congr (completeListEquivFin flags hcover hnd)).trans (Fintype.card_fin _)

/-- A list of 873 active flags gives 937 variables, without assuming a variable bijection. -/
def numbering937 (c : TwentyConditions) (flags : List (ActiveFour c))
    (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup) (hlen : flags.length = 873) :
    ReducedTwentyVariable c ≃ Fin 937 := by
  have hs : 64 + flags.length = 937 := by omega
  exact (sequentialTwentyNumbering c flags hcover hnd).trans (finCongr hs)

/-- Casting the total size to 937 preserves every variable's numerical position. -/
theorem numbering937_val (c : TwentyConditions) (flags : List (ActiveFour c))
    (hcover : ∀ f, f ∈ flags) (hnd : flags.Nodup) (hlen : flags.length = 873)
    (v : ReducedTwentyVariable c) :
    (numbering937 c flags hcover hnd hlen v).val =
      (sequentialTwentyNumbering c flags hcover hnd v).val := by
  have hcast {a b : ℕ} (h : a = b) (i : Fin a) : (finCongr h i).val = i.val := by
    cases h
    rfl
  change (finCongr (show 64 + flags.length = 937 by omega)
    (sequentialTwentyNumbering c flags hcover hnd v)).val = _
  exact hcast _ _

private noncomputable def activeFlagsFintype (c : TwentyConditions) : Fintype (ActiveFour c) := by
  classical
  unfold ActiveFour
  infer_instance

/-- A reference order of all flags; external generators may use another verified order. -/
noncomputable def canonicalFlagList (c : TwentyConditions) : List (ActiveFour c) := by
  classical
  letI := activeFlagsFintype c
  exact Finset.univ.toList

theorem mem_canonicalFlagList (c : TwentyConditions) (f : ActiveFour c) :
    f ∈ canonicalFlagList c := by
  classical
  letI := activeFlagsFintype c
  change f ∈ (Finset.univ : Finset (ActiveFour c)).toList
  exact Finset.mem_toList.mpr (Finset.mem_univ f)

theorem nodup_canonicalFlagList (c : TwentyConditions) : (canonicalFlagList c).Nodup := by
  classical
  letI := activeFlagsFintype c
  change (Finset.univ : Finset (ActiveFour c)).toList.Nodup
  exact Finset.nodup_toList _

/-- The reference list discharges both list premises of the numbering construction. -/
noncomputable def canonicalSequentialNumbering (c : TwentyConditions) :
    ReducedTwentyVariable c ≃ Fin (64 + (canonicalFlagList c).length) :=
  sequentialTwentyNumbering c (canonicalFlagList c) (mem_canonicalFlagList c)
    (nodup_canonicalFlagList c)

/-- Complete flag arrays replace the arbitrary-numbering premise in the token interface. -/
theorem first_twenty_eight_of_sequentially_numbered_tokens {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (flags : ∀ i, List (ActiveFour (@extractedConditions (R16 i) (D16 i))))
    (hcover : ∀ i f, f ∈ flags i) (hnd : ∀ i, (flags i).Nodup)
    (tokens : Fin m → List ℤ)
    (input : ∀ i, List (List (SignedLiteral (Fin (64 + (flags i).length)))))
    (hdecode : ∀ i, decodeDimacsTokens (64 + (flags i).length) (tokens i) = some (input i))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (allReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (sequentialTwentyNumbering (@extractedConditions (R16 i) (D16 i))
        (flags i) (hcover i) (hnd i)) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  exact first_twenty_eight_of_dimacs_tokens R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 (fun i => 64 + (flags i).length)
    (fun i => sequentialTwentyNumbering (@extractedConditions (R16 i) (D16 i))
      (flags i) (hcover i) (hnd i)) tokens input hdecode hmatch hunsat

end A403114
