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

end A403114
