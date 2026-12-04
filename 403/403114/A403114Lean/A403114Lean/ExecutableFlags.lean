import A403114Lean.SequentialNumbering
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup

/-! Enumerate active flags from fixed-cardinality sublists rather than enumerating
all subsets. Completeness and uniqueness of the generated flags are proved. -/
namespace A403114

/-- Enumerate sets of the requested cardinality from the vertex list. -/
def vertexSetsOfCard (n k : ℕ) : List (Finset (Fin n)) :=
  (((List.finRange n).sublistsLen k).map List.toFinset).dedup

theorem mem_vertexSetsOfCard (n k : ℕ) (s : Finset (Fin n)) :
    s ∈ vertexSetsOfCard n k ↔ s.card = k := by
  constructor
  · intro h
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hx
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).sublist hsub)]
    exact hlen
  · intro hs
    let xs := (List.finRange n).filter (fun v => v ∈ s)
    have hset : xs.toFinset = s := by
      ext v
      simp [xs]
    have hlen : xs.length = k := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hset, hs]
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    exact ⟨xs, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩, hset⟩

theorem nodup_vertexSetsOfCard (n k : ℕ) : (vertexSetsOfCard n k).Nodup :=
  List.nodup_dedup _

/-- Candidate lists never exceed the binomial number of sublists examined. -/
theorem length_vertexSetsOfCard_le (n k : ℕ) :
    (vertexSetsOfCard n k).length ≤ n.choose k := by
  calc
    _ ≤ (((List.finRange n).sublistsLen k).map List.toFinset).length :=
      (List.dedup_sublist _).length_le
    _ = n.choose k := by simp [List.length_sublistsLen]

/-- Retain exactly the four-sets whose fixed edges allow a homogeneous colour. -/
def activeFlagSets (c : TwentyConditions) : List (Finset (Fin 20)) :=
  (vertexSetsOfCard 20 4).filter (fun s => (c s).isSome)

theorem mem_activeFlagSets (c : TwentyConditions) (s : Finset (Fin 20)) :
    s ∈ activeFlagSets c ↔ s.card = 4 ∧ (c s).isSome = true := by
  simp [activeFlagSets, mem_vertexSetsOfCard]

def executableFlagList (c : TwentyConditions) : List (ActiveFour c) :=
  (activeFlagSets c).attach.map (fun s =>
    ⟨s.val, (mem_activeFlagSets c s.val).mp s.property⟩)

theorem mem_executableFlagList (c : TwentyConditions) (f : ActiveFour c) :
    f ∈ executableFlagList c := by
  apply List.mem_map.mpr
  have hm : f.val ∈ activeFlagSets c := (mem_activeFlagSets c f.val).mpr f.property
  refine ⟨⟨f.val, hm⟩, by simp, ?_⟩
  rfl

theorem nodup_executableFlagList (c : TwentyConditions) : (executableFlagList c).Nodup := by
  unfold executableFlagList
  have hn : (activeFlagSets c).Nodup := (nodup_vertexSetsOfCard 20 4).filter _
  apply hn.attach.map
  intro x y h
  apply Subtype.ext
  exact congrArg (fun f : ActiveFour c => f.val) h

theorem length_executableFlagList_le (c : TwentyConditions) :
    (executableFlagList c).length ≤ 4845 := by
  calc
    _ = (activeFlagSets c).length := by simp [executableFlagList]
    _ ≤ (vertexSetsOfCard 20 4).length := List.length_filter_le _ _
    _ ≤ (20 : ℕ).choose 4 := length_vertexSetsOfCard_le 20 4
    _ = 4845 := by decide

/-- The executable enumeration supplies the two list proofs needed for numbering. -/
def executableTwentyNumbering (c : TwentyConditions) :
    ReducedTwentyVariable c ≃ Fin (64 + (executableFlagList c).length) :=
  sequentialTwentyNumbering c (executableFlagList c) (mem_executableFlagList c)
    (nodup_executableFlagList c)

/-- Generated flags discharge completeness and uniqueness in the token interface. -/
theorem first_twenty_eight_of_executable_flags {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (tokens : Fin m → List ℤ)
    (input : ∀ i, List (List (SignedLiteral (Fin (64 + (executableFlagList (@extractedConditions (R16 i) (D16 i))).length)))))
    (hdecode : ∀ i, decodeDimacsTokens (64 + (executableFlagList (@extractedConditions (R16 i) (D16 i))).length) (tokens i) = some (input i))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (allReducedBlocks (@extractedConditions (R16 i) (D16 i)))
      (executableTwentyNumbering (@extractedConditions (R16 i) (D16 i))) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  exact first_twenty_eight_of_sequentially_numbered_tokens R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 (fun i => executableFlagList (@extractedConditions (R16 i) (D16 i)))
    (fun i => mem_executableFlagList (@extractedConditions (R16 i) (D16 i)))
    (fun i => nodup_executableFlagList (@extractedConditions (R16 i) (D16 i)))
    tokens input hdecode hmatch hunsat

end A403114
