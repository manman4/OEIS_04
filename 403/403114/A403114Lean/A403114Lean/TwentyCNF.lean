import A403114Lean.ClauseEncoding
import A403114Lean.DisjointFours

/-! A finite family of clauses for the order-twenty forbidden configurations.
The condition lists are symbolic: their correspondence to actual edge tests is
an explicit premise, separate from the correctness of the auxiliary clauses. -/
namespace A403114

abbrev CrossPosition := Fin 4 × Fin 16
abbrev TwentyCondition := Option (List (SignedLiteral CrossPosition))
abbrev TwentyConditions := Finset (Fin 20) → TwentyCondition
abbrev TwentyVariable := CrossPosition ⊕ Finset (Fin 20)

/-- `none` means that fixed edges already make the set nonhomogeneous.
`some []` means that the homogeneity condition is always satisfied. -/
def OptionalConditionHolds (v : CrossPosition → Prop) : TwentyCondition → Prop
  | none => False
  | some ls => ConditionHolds v ls

/-- Lift a cross-edge literal into the common space of edge and flag variables. -/
def liftCrossLiteral := mapLiteral (Sum.inl : CrossPosition → TwentyVariable)

/-- The flag for a four-set is equivalent to its required edge literals.
An impossible four-set is assigned a false flag. -/
def fourFlagHolds (c : TwentyConditions) (v : TwentyVariable → Prop)
    (s : Finset (Fin 20)) : Prop :=
  match c s with
  | none => ClauseHolds v [(Sum.inr s, false)]
  | some ls => CNFHolds v (conjunctionClauses (Sum.inr s) (ls.map liftCrossLiteral))

theorem fourFlagHolds_iff (c : TwentyConditions) (v : TwentyVariable → Prop)
    (s : Finset (Fin 20)) :
    fourFlagHolds c v s ↔
      (v (Sum.inr s) ↔ OptionalConditionHolds (v ∘ Sum.inl) (c s)) := by
  cases h : c s with
  | none => simp [fourFlagHolds, h, ClauseHolds, LiteralHolds, OptionalConditionHolds]
  | some ls =>
    simp only [fourFlagHolds, h, conjunctionClauses_iff, OptionalConditionHolds]
    exact iff_congr Iff.rfl (conditionHolds_map v Sum.inl ls)

/-- A finite, quantified clausal specification; it does not prescribe DIMACS indices. -/
def TwentyCNFHolds (c : TwentyConditions) (v : TwentyVariable → Prop) : Prop :=
  (∀ s : Finset (Fin 20), s.card = 4 → fourFlagHolds c v s) ∧
  (∀ s : Finset (Fin 20), s.card = 5 →
    match c s with
    | none => True
    | some ls => ClauseHolds v ((ls.map liftCrossLiteral).map negateLiteral)) ∧
  ∀ s t : Finset (Fin 20), s.card = 4 → t.card = 4 → Disjoint s t →
    ClauseHolds v [(Sum.inr s, false), (Sum.inr t, false)]

/-- Exact logical content of the auxiliary clauses, including both directions
of each conjunction definition. -/
theorem twentyCNFHolds_iff (c : TwentyConditions) (v : TwentyVariable → Prop) :
    TwentyCNFHolds c v ↔
      (∀ s : Finset (Fin 20), s.card = 4 →
        (v (Sum.inr s) ↔ OptionalConditionHolds (v ∘ Sum.inl) (c s))) ∧
      (∀ s : Finset (Fin 20), s.card = 5 →
        ¬OptionalConditionHolds (v ∘ Sum.inl) (c s)) ∧
      ∀ s t : Finset (Fin 20), s.card = 4 → t.card = 4 → Disjoint s t →
        ¬(v (Sum.inr s) ∧ v (Sum.inr t)) := by
  have hfive (s : Finset (Fin 20)) :
      (match c s with
      | none => True
      | some ls => ClauseHolds v ((ls.map liftCrossLiteral).map negateLiteral)) ↔
        ¬OptionalConditionHolds (v ∘ Sum.inl) (c s) := by
    cases h : c s with
    | none => simp [OptionalConditionHolds]
    | some ls =>
      simp only [OptionalConditionHolds, clauseHolds_negated_condition]
      exact not_congr (conditionHolds_map v Sum.inl ls)
  constructor
  · rintro ⟨h4, h5, hp⟩
    exact ⟨fun s hs => (fourFlagHolds_iff c v s).mp (h4 s hs),
      fun s hs => (hfive s).mp (h5 s hs),
      fun s t hs ht hd => (clauseHolds_exclusion v _ _).mp (hp s t hs ht hd)⟩
  · rintro ⟨h4, h5, hp⟩
    exact ⟨fun s hs => (fourFlagHolds_iff c v s).mpr (h4 s hs),
      fun s hs => (hfive s).mpr (h5 s hs),
      fun s t hs ht hd => (clauseHolds_exclusion v _ _).mpr (hp s t hs ht hd)⟩

/-- Admissible condition lists must characterize homogeneity for every cross matrix. -/
def TwentyConditionsCorrect (R : SimpleGraph (Fin 16)) (c : TwentyConditions) : Prop :=
  ∀ b : Fin 4 → Fin 16 → Bool, ∀ s : Finset (Fin 20),
    s.card = 4 ∨ s.card = 5 →
      (Homogeneous (crossGraph R b) (s : Set (Fin 20)) ↔
        OptionalConditionHolds (fun e => b e.1 e.2 = true) (c s))

/-- A graph avoiding the forbidden configurations extends to a satisfying
assignment by assigning each flag its actual homogeneity condition. -/
theorem twentyCNF_extension (R : SimpleGraph (Fin 16)) (c : TwentyConditions)
    (hc : TwentyConditionsCorrect R c) (b : Fin 4 → Fin 16 → Bool) :
    (∃ v : TwentyVariable → Prop,
      (∀ e, v (Sum.inl e) ↔ b e.1 e.2 = true) ∧ TwentyCNFHolds c v) ↔
      (∀ s : Finset (Fin 20), s.card = 5 →
        ¬Homogeneous (crossGraph R b) (s : Set (Fin 20))) ∧
      NoDisjointHomogeneousFours (crossGraph R b) := by
  classical
  constructor
  · rintro ⟨v, he, hv⟩
    have heq : v ∘ Sum.inl = (fun e : CrossPosition => b e.1 e.2 = true) := by
      funext e
      exact propext (he e)
    obtain ⟨h4, h5, hp⟩ := (twentyCNFHolds_iff c v).mp hv
    refine ⟨?_, (noDisjointHomogeneousFours_iff _).mpr ?_⟩
    · intro s hs hh
      apply h5 s hs
      rw [heq]
      exact (hc b s (Or.inr hs)).mp hh
    · intro s t hs ht hd ⟨hhs, hht⟩
      apply hp s t hs ht hd
      constructor
      · apply (h4 s hs).mpr
        rw [heq]
        exact (hc b s (Or.inl hs)).mp hhs
      · apply (h4 t ht).mpr
        rw [heq]
        exact (hc b t (Or.inl ht)).mp hht
  · rintro ⟨h5, hp⟩
    let edge : CrossPosition → Prop := fun e => b e.1 e.2 = true
    let v : TwentyVariable → Prop := Sum.elim edge (fun s => OptionalConditionHolds edge (c s))
    refine ⟨v, fun _ => Iff.rfl, (twentyCNFHolds_iff c v).mpr ?_⟩
    refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
    · intro s hs hcond
      exact h5 s hs ((hc b s (Or.inr hs)).mpr hcond)
    · intro s t hs ht hd ⟨hcs, hct⟩
      exact (noDisjointHomogeneousFours_iff _).mp hp s t hs ht hd
        ⟨(hc b s (Or.inl hs)).mpr hcs, (hc b t (Or.inl ht)).mpr hct⟩

/-- Unsatisfiability of a correctly encoded finite family supplies the previous
semantic cross-matrix obligation. The external CNF/data premises remain explicit. -/
theorem a_twenty_le_of_cnf_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (hcomplete : RearCatalogueComplete R)
    (c : Fin m → TwentyConditions) (hc : ∀ i, TwentyConditionsCorrect (R i) (c i))
    (hunsat : ∀ i, ¬∃ v : TwentyVariable → Prop, TwentyCNFHolds (c i) v) : a 20 ≤ 6 := by
  apply a_twenty_le_of_cross_unsat h12 R hcomplete
  intro i b ⟨hfixed, hp⟩
  obtain ⟨v, _, hv⟩ := (twentyCNF_extension (R i) (c i) (hc i) b).mpr ⟨hfixed.2.1, hp⟩
  exact hunsat i ⟨v, hv⟩

/-- The two catalogue interfaces and the clausal finite check connect to all 28 values. -/
theorem first_twenty_eight_of_cnf_unsat {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (hcomplete16 : RearCatalogueComplete R16)
    (c20 : Fin m → TwentyConditions)
    (hc20 : ∀ i, TwentyConditionsCorrect (R16 i) (c20 i))
    (hunsat20 : ∀ i, ¬∃ v : TwentyVariable → Prop, TwentyCNFHolds (c20 i) v) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  exact first_twenty_eight_of_upper_twelve_and_twenty h12
    (a_twenty_le_of_cnf_unsat h12 R16 hcomplete16 c20 hc20 hunsat20)

end A403114
