import A403114Lean.CrossConditions

/-! Omit flags for four-sets made nonhomogeneous by fixed internal edges.
Restriction and extension of assignments prove equisatisfiability with the
full clausal specification; no variable numbers are prescribed here. -/
namespace A403114

/-- Only four-sets with a possible homogeneous condition receive flags. -/
def ActiveFour (c : TwentyConditions) :=
  {s : Finset (Fin 20) // s.card = 4 ∧ (c s).isSome = true}

abbrev ReducedTwentyVariable (c : TwentyConditions) := CrossPosition ⊕ ActiveFour c

def reducedFourFlagHolds (c : TwentyConditions) (v : ReducedTwentyVariable c → Prop)
    (f : ActiveFour c) : Prop :=
  match c f.val with
  | none => False
  | some ls => CNFHolds v (conjunctionClauses (Sum.inr f)
      (ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c))))

theorem reducedFourFlagHolds_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) (f : ActiveFour c) :
    reducedFourFlagHolds c v f ↔
      (v (Sum.inr f) ↔ OptionalConditionHolds (v ∘ Sum.inl) (c f.val)) := by
  cases h : c f.val with
  | none =>
    have hh := f.property.2
    simp [h] at hh
  | some ls =>
    simp only [reducedFourFlagHolds, h, conjunctionClauses_iff, OptionalConditionHolds]
    exact iff_congr Iff.rfl (conditionHolds_map v Sum.inl ls)

/-- Retain only possible four-set flags, with the same five-set exclusions. -/
def ReducedTwentyCNFHolds (c : TwentyConditions) (v : ReducedTwentyVariable c → Prop) : Prop :=
  (∀ f : ActiveFour c, reducedFourFlagHolds c v f) ∧
  (∀ s : Finset (Fin 20), s.card = 5 →
    match c s with
    | none => True
    | some ls => ClauseHolds v
        ((ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c))).map negateLiteral)) ∧
  ∀ f g : ActiveFour c, Disjoint f.val g.val →
    ClauseHolds v [(Sum.inr f, false), (Sum.inr g, false)]

theorem reducedTwentyCNFHolds_iff (c : TwentyConditions)
    (v : ReducedTwentyVariable c → Prop) :
    ReducedTwentyCNFHolds c v ↔
      (∀ f : ActiveFour c,
        (v (Sum.inr f) ↔ OptionalConditionHolds (v ∘ Sum.inl) (c f.val))) ∧
      (∀ s : Finset (Fin 20), s.card = 5 →
        ¬OptionalConditionHolds (v ∘ Sum.inl) (c s)) ∧
      ∀ f g : ActiveFour c, Disjoint f.val g.val →
        ¬(v (Sum.inr f) ∧ v (Sum.inr g)) := by
  have hfive (s : Finset (Fin 20)) :
      (match c s with
      | none => True
      | some ls => ClauseHolds v
          ((ls.map (mapLiteral (Sum.inl : CrossPosition → ReducedTwentyVariable c))).map negateLiteral)) ↔
        ¬OptionalConditionHolds (v ∘ Sum.inl) (c s) := by
    cases h : c s with
    | none => simp [OptionalConditionHolds]
    | some ls =>
      simp only [OptionalConditionHolds, clauseHolds_negated_condition]
      exact not_congr (conditionHolds_map v Sum.inl ls)
  constructor
  · rintro ⟨h4, h5, hp⟩
    exact ⟨fun f => (reducedFourFlagHolds_iff c v f).mp (h4 f),
      fun s hs => (hfive s).mp (h5 s hs),
      fun f g hd => (clauseHolds_exclusion v _ _).mp (hp f g hd)⟩
  · rintro ⟨h4, h5, hp⟩
    exact ⟨fun f => (reducedFourFlagHolds_iff c v f).mpr (h4 f),
      fun s hs => (hfive s).mpr (h5 s hs),
      fun f g hd => (clauseHolds_exclusion v _ _).mpr (hp f g hd)⟩

/-- Forget the flags that have no variable in the reduced specification. -/
def restrictTwentyAssignment (c : TwentyConditions) (v : TwentyVariable → Prop) :
    ReducedTwentyVariable c → Prop :=
  Sum.elim (fun e => v (Sum.inl e)) (fun f => v (Sum.inr f.val))

/-- Restore every omitted flag as false; flags outside four-sets are unused. -/
noncomputable def extendReducedAssignment (c : TwentyConditions)
    (w : ReducedTwentyVariable c → Prop) : TwentyVariable → Prop := by
  classical
  exact Sum.elim (fun e => w (Sum.inl e))
    (fun s => if h : s.card = 4 ∧ (c s).isSome = true then w (Sum.inr ⟨s, h⟩) else False)

theorem reducedTwentyCNF_restrict (c : TwentyConditions) (v : TwentyVariable → Prop)
    (hv : TwentyCNFHolds c v) : ReducedTwentyCNFHolds c (restrictTwentyAssignment c v) := by
  obtain ⟨h4, h5, hp⟩ := (twentyCNFHolds_iff c v).mp hv
  apply (reducedTwentyCNFHolds_iff c _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact h4 f.val f.property.1
  · exact h5
  · intro f g hd
    exact hp f.val g.val f.property.1 g.property.1 hd

/-- The omitted flags cannot create any forbidden pair when set to false. -/
theorem twentyCNF_extend (c : TwentyConditions) (w : ReducedTwentyVariable c → Prop)
    (hw : ReducedTwentyCNFHolds c w) : TwentyCNFHolds c (extendReducedAssignment c w) := by
  classical
  obtain ⟨h4, h5, hp⟩ := (reducedTwentyCNFHolds_iff c w).mp hw
  apply (twentyCNFHolds_iff c _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    by_cases ha : s.card = 4 ∧ (c s).isSome = true
    · simpa only [extendReducedAssignment, Sum.elim_inr, Sum.elim_inl, dif_pos ha,
        Function.comp_def] using h4 ⟨s, ha⟩
    · have hn : c s = none := by
        cases hcs : c s with
        | none => rfl
        | some ls => exact False.elim (ha ⟨hs, by simp [hcs]⟩)
      simp [extendReducedAssignment, hn, OptionalConditionHolds]
  · exact h5
  · intro s t _ _ hd ⟨hvs, hvt⟩
    have hsactive : s.card = 4 ∧ (c s).isSome = true := by
      by_contra hn
      simp [extendReducedAssignment, hn] at hvs
    have htactive : t.card = 4 ∧ (c t).isSome = true := by
      by_contra hn
      simp [extendReducedAssignment, hn] at hvt
    apply hp ⟨s, hsactive⟩ ⟨t, htactive⟩ hd
    constructor
    · simpa [extendReducedAssignment, hsactive] using hvs
    · simpa [extendReducedAssignment, htactive] using hvt

/-- Removing impossible four-set flags preserves satisfiability in both directions. -/
theorem reducedTwentyCNF_equisatisfiable (c : TwentyConditions) :
    (∃ w : ReducedTwentyVariable c → Prop, ReducedTwentyCNFHolds c w) ↔
      ∃ v : TwentyVariable → Prop, TwentyCNFHolds c v := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨extendReducedAssignment c w, twentyCNF_extend c w hw⟩
  · rintro ⟨v, hv⟩
    exact ⟨restrictTwentyAssignment c v, reducedTwentyCNF_restrict c v hv⟩

/-- An unsatisfiable reduced specification is enough for the order-twenty upper bound. -/
theorem a_twenty_le_of_reduced_cnf_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (D : ∀ i, DecidableRel (R i).Adj)
    (hcomplete : RearCatalogueComplete R)
    (hunsat : ∀ i, ¬∃ w : ReducedTwentyVariable (@extractedConditions (R i) (D i)) → Prop,
      ReducedTwentyCNFHolds (@extractedConditions (R i) (D i)) w) : a 20 ≤ 6 := by
  apply a_twenty_le_of_extracted_cnf_unsat h12 R D hcomplete
  intro i hv
  exact hunsat i ((reducedTwentyCNF_equisatisfiable _).mpr hv)

/-- The reduced symbolic clauses connect to all reported values under the external premises. -/
theorem first_twenty_eight_of_reduced_cnf_unsat {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (hunsat20 : ∀ i, ¬∃ w : ReducedTwentyVariable (@extractedConditions (R16 i) (D16 i)) → Prop,
      ReducedTwentyCNFHolds (@extractedConditions (R16 i) (D16 i)) w) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  apply first_twenty_eight_of_extracted_cnf_unsat R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16
  intro i hv
  exact hunsat20 i ((reducedTwentyCNF_equisatisfiable _).mpr hv)

end A403114
