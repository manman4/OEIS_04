import A403114Lean.Definitions

/-! Clausal equivalence for a conjunction flag and for forbidden conjunctions.
Assignments are propositions, so these lemmas concern the logic of the encoding,
independently of a solver or a numbering of variables. -/
namespace A403114

abbrev SignedLiteral (α : Type*) := α × Bool

def LiteralHolds {α : Type*} (v : α → Prop) (l : SignedLiteral α) : Prop :=
  if l.2 then v l.1 else ¬v l.1

def ClauseHolds {α : Type*} (v : α → Prop) (c : List (SignedLiteral α)) : Prop :=
  ∃ l ∈ c, LiteralHolds v l

def CNFHolds {α : Type*} (v : α → Prop) (cs : List (List (SignedLiteral α))) : Prop :=
  ∀ c ∈ cs, ClauseHolds v c

def ConditionHolds {α : Type*} (v : α → Prop) (ls : List (SignedLiteral α)) : Prop :=
  ∀ l ∈ ls, LiteralHolds v l

def negateLiteral {α : Type*} (l : SignedLiteral α) : SignedLiteral α := (l.1, !l.2)

theorem literalHolds_negate {α : Type*} (v : α → Prop) (l : SignedLiteral α) :
    LiteralHolds v (negateLiteral l) ↔ ¬LiteralHolds v l := by
  classical
  rcases l with ⟨x, b⟩
  cases b <;> simp [LiteralHolds, negateLiteral]

/-- A clause forbidding all literals in a condition from holding together. -/
theorem clauseHolds_negated_condition {α : Type*} (v : α → Prop)
    (ls : List (SignedLiteral α)) :
    ClauseHolds v (ls.map negateLiteral) ↔ ¬ConditionHolds v ls := by
  classical
  constructor
  · rintro ⟨l, hl, hh⟩ hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact (literalHolds_negate v k).mp hh (hc k hk)
  · intro hn
    have hx : ∃ l ∈ ls, ¬LiteralHolds v l := by
      by_contra h
      apply hn
      intro l hl
      by_contra hh
      exact h ⟨l, hl, hh⟩
    obtain ⟨l, hl, hh⟩ := hx
    exact ⟨negateLiteral l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (literalHolds_negate v l).mpr hh⟩

/-- Each required literal is implied by the flag; the final clause supplies the converse. -/
def conjunctionClauses {α : Type*} (y : α) (ls : List (SignedLiteral α)) :
    List (List (SignedLiteral α)) :=
  ls.map (fun l => [(y, false), l]) ++ [[(y, true)] ++ ls.map negateLiteral]

theorem conjunctionClauses_iff {α : Type*} (v : α → Prop) (y : α)
    (ls : List (SignedLiteral α)) :
    CNFHolds v (conjunctionClauses y ls) ↔ (v y ↔ ConditionHolds v ls) := by
  classical
  have hbinary (l : SignedLiteral α) :
      ClauseHolds v [(y, false), l] ↔ (v y → LiteralHolds v l) := by
    simp [ClauseHolds, LiteralHolds]
    tauto
  have hlast : ClauseHolds v ([(y, true)] ++ ls.map negateLiteral) ↔
      (ConditionHolds v ls → v y) := by
    change (∃ l ∈ [(y, true)] ++ ls.map negateLiteral, LiteralHolds v l) ↔ _
    simp only [List.mem_append, or_and_right, exists_or]
    change ((∃ l, l ∈ [(y, true)] ∧ LiteralHolds v l) ∨
      ClauseHolds v (ls.map negateLiteral)) ↔ _
    rw [clauseHolds_negated_condition]
    simp [LiteralHolds]
    tauto
  constructor
  · intro h
    constructor
    · intro hy l hl
      exact (hbinary l).mp (h _ (List.mem_append_left _
        (List.mem_map.mpr ⟨l, hl, rfl⟩))) hy
    · exact hlast.mp (h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
      exact (hbinary l).mpr (fun hy => h.mp hy l hl)
    · have heq := List.mem_singleton.mp hc
      subst c
      exact hlast.mpr h.mpr

/-- A two-negative-literal clause excludes the simultaneous flags. -/
theorem clauseHolds_exclusion {α : Type*} (v : α → Prop) (y z : α) :
    ClauseHolds v [(y, false), (z, false)] ↔ ¬(v y ∧ v z) := by
  classical
  simp [ClauseHolds, LiteralHolds]
  tauto

def mapLiteral {α β : Type*} (f : α → β) (l : SignedLiteral α) : SignedLiteral β :=
  (f l.1, l.2)

theorem literalHolds_map {α β : Type*} (v : β → Prop) (f : α → β)
    (l : SignedLiteral α) : LiteralHolds v (mapLiteral f l) ↔ LiteralHolds (v ∘ f) l := by
  rfl

theorem conditionHolds_map {α β : Type*} (v : β → Prop) (f : α → β)
    (ls : List (SignedLiteral α)) :
    ConditionHolds v (ls.map (mapLiteral f)) ↔ ConditionHolds (v ∘ f) ls := by
  constructor
  · intro h l hl
    exact (literalHolds_map v f l).mp (h _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  · intro h l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact (literalHolds_map v f k).mpr (h k hk)

end A403114
