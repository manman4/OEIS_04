import A403114Lean.ClauseEncoding

/-! Reindex variables without changing the meaning or satisfiability of a CNF. -/
namespace A403114

theorem clauseHolds_map {α β : Type*} (v : β → Prop) (f : α → β)
    (c : List (SignedLiteral α)) :
    ClauseHolds v (c.map (mapLiteral f)) ↔ ClauseHolds (v ∘ f) c := by
  constructor
  · rintro ⟨l, hl, hh⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact ⟨k, hk, (literalHolds_map v f k).mp hh⟩
  · rintro ⟨l, hl, hh⟩
    exact ⟨mapLiteral f l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (literalHolds_map v f l).mpr hh⟩

theorem cnfHolds_map {α β : Type*} (v : β → Prop) (f : α → β)
    (cs : List (List (SignedLiteral α))) :
    CNFHolds v (cs.map (fun c => c.map (mapLiteral f))) ↔ CNFHolds (v ∘ f) cs := by
  constructor
  · intro h c hc
    exact (clauseHolds_map v f c).mp (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (clauseHolds_map v f d).mpr (h d hd)

/-- Bijective variable numbering preserves the existence of a satisfying assignment. -/
theorem cnf_equisatisfiable_of_equiv {α β : Type*} (e : α ≃ β)
    (cs : List (List (SignedLiteral α))) :
    (∃ v : β → Prop, CNFHolds v (cs.map (fun c => c.map (mapLiteral e)))) ↔
      ∃ w : α → Prop, CNFHolds w cs := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ e, (cnfHolds_map v e cs).mp hv⟩
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e.symm, (cnfHolds_map _ e cs).mpr ?_⟩
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hw


/-- Literal order and multiplicity do not affect the meaning of a clause. -/
theorem clauseHolds_congr_mem {α : Type*} (v : α → Prop)
    (c d : List (SignedLiteral α)) (h : ∀ l, l ∈ c ↔ l ∈ d) :
    ClauseHolds v c ↔ ClauseHolds v d := by
  constructor
  · rintro ⟨l, hl, hh⟩
    exact ⟨l, (h l).mp hl, hh⟩
  · rintro ⟨l, hl, hh⟩
    exact ⟨l, (h l).mpr hl, hh⟩

/-- Clause order and multiplicity do not affect a CNF. -/
theorem cnfHolds_congr_mem {α : Type*} (v : α → Prop)
    (cs ds : List (List (SignedLiteral α))) (h : ∀ c, c ∈ cs ↔ c ∈ ds) :
    CNFHolds v cs ↔ CNFHolds v ds := by
  constructor
  · intro hv c hc
    exact hv c ((h c).mpr hc)
  · intro hv c hc
    exact hv c ((h c).mp hc)

/-- Compare clause families by their literal sets, in both directions. -/
theorem cnfHolds_congr_literal_sets {α : Type*} (v : α → Prop)
    (cs ds : List (List (SignedLiteral α)))
    (hforward : ∀ c ∈ cs, ∃ d ∈ ds, ∀ l, l ∈ c ↔ l ∈ d)
    (hbackward : ∀ d ∈ ds, ∃ c ∈ cs, ∀ l, l ∈ c ↔ l ∈ d) :
    CNFHolds v cs ↔ CNFHolds v ds := by
  constructor
  · intro hv d hd
    obtain ⟨c, hc, he⟩ := hbackward d hd
    exact (clauseHolds_congr_mem v c d he).mp (hv c hc)
  · intro hv c hc
    obtain ⟨d, hd, he⟩ := hforward c hc
    exact (clauseHolds_congr_mem v c d he).mpr (hv d hd)

/-- Flattening a list of clause blocks conjoins exactly those blocks. -/
theorem cnfHolds_flatMap {α : Type*} (v : α → Prop)
    (blocks : List (List (List (SignedLiteral α)))) :
    CNFHolds v (blocks.flatMap id) ↔ ∀ b ∈ blocks, CNFHolds v b := by
  constructor
  · intro h b hb c hc
    exact h c (List.mem_flatMap.mpr ⟨b, hb, hc⟩)
  · intro h c hc
    obtain ⟨b, hb, hbc⟩ := List.mem_flatMap.mp hc
    exact h b hb c hbc

end A403114
