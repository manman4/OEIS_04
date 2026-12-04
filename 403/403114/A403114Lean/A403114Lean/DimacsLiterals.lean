import A403114Lean.ClauseRenaming

/-! DIMACS literals use signed one-based variable numbers. Zero is rejected as a
literal; stripping clause terminators and parsing file text are separate tasks. -/
namespace A403114

/-- Positive/negative integers encode positive/negative typed literals. -/
def encodeDimacsLiteral {n : ℕ} (l : SignedLiteral (Fin n)) : ℤ :=
  if l.2 then ((l.1.val + 1 : ℕ) : ℤ) else -((l.1.val + 1 : ℕ) : ℤ)

/-- Decode only nonzero literals whose one-based variable number is in range. -/
def decodeDimacsLiteral (n : ℕ) (k : ℤ) : Option (SignedLiteral (Fin n)) :=
  if h : 0 < k.natAbs ∧ k.natAbs ≤ n then
    some (⟨k.natAbs - 1, by omega⟩, decide (0 < k))
  else none

theorem natAbs_encodeDimacsLiteral {n : ℕ} (l : SignedLiteral (Fin n)) :
    (encodeDimacsLiteral l).natAbs = l.1.val + 1 := by
  rcases l with ⟨i, b⟩
  cases b with
  | false =>
    change (-((i.val + 1 : ℕ) : ℤ)).natAbs = i.val + 1
    rw [Int.natAbs_neg]
    rfl
  | true => rfl

theorem encodeDimacsLiteral_pos_iff {n : ℕ} (l : SignedLiteral (Fin n)) :
    0 < encodeDimacsLiteral l ↔ l.2 = true := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [encodeDimacsLiteral]

theorem encodeDimacsLiteral_ne_zero {n : ℕ} (l : SignedLiteral (Fin n)) :
    encodeDimacsLiteral l ≠ 0 := by
  have h := natAbs_encodeDimacsLiteral l
  intro hz
  rw [hz] at h
  simp at h

theorem decodeDimacsLiteral_zero (n : ℕ) : decodeDimacsLiteral n 0 = none := by
  simp [decodeDimacsLiteral]

/-- Rejection is precisely the zero or out-of-range condition. -/
theorem decodeDimacsLiteral_none_iff (n : ℕ) (k : ℤ) :
    decodeDimacsLiteral n k = none ↔ k = 0 ∨ n < k.natAbs := by
  unfold decodeDimacsLiteral
  split_ifs with h
  · simp only [false_iff]
    rintro (hz | hout)
    · subst k
      simp at h
    · omega
  · simp only [true_iff]
    have hn : k.natAbs = 0 ∨ n < k.natAbs := by omega
    simpa using hn

/-- The sign and the one-based offset both survive a round trip. -/
theorem decode_encodeDimacsLiteral {n : ℕ} (l : SignedLiteral (Fin n)) :
    decodeDimacsLiteral n (encodeDimacsLiteral l) = some l := by
  have hi := l.1.isLt
  have hv : 0 < (encodeDimacsLiteral l).natAbs ∧ (encodeDimacsLiteral l).natAbs ≤ n := by
    rw [natAbs_encodeDimacsLiteral]
    omega
  have hsign : decide (0 < encodeDimacsLiteral l) = l.2 := by
    have hp := encodeDimacsLiteral_pos_iff l
    cases hb : l.2 with
    | false =>
      have hn : ¬0 < encodeDimacsLiteral l := by simpa [hb] using hp
      simp [hn]
    | true =>
      have hn : 0 < encodeDimacsLiteral l := by simpa [hb] using hp
      simp [hn]
  unfold decodeDimacsLiteral
  rw [dif_pos hv]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    change (encodeDimacsLiteral l).natAbs - 1 = l.1.val
    rw [natAbs_encodeDimacsLiteral]
    omega
  · exact hsign

/-- Successful decoding reconstructs the original integer literal. -/
theorem encode_decodeDimacsLiteral {n : ℕ} (k : ℤ) (l : SignedLiteral (Fin n))
    (h : decodeDimacsLiteral n k = some l) : encodeDimacsLiteral l = k := by
  unfold decodeDimacsLiteral at h
  split_ifs at h with hk
  · have hl := Option.some.inj h
    subst l
    by_cases hp : 0 < k
    · simp only [encodeDimacsLiteral, decide_eq_true hp, if_true]
      have hnonneg : 0 ≤ k := by omega
      have habs : (k.natAbs : ℤ) = k := by
        rw [Int.natCast_natAbs, abs_of_nonneg hnonneg]
      have hsub : k.natAbs - 1 + 1 = k.natAbs := by omega
      simpa only [hsub] using habs
    · simp only [encodeDimacsLiteral, decide_eq_false hp, Bool.false_eq_true, if_false]
      have hnonpos : k ≤ 0 := by omega
      have habs : -((k.natAbs : ℕ) : ℤ) = k := by
        rw [Int.natCast_natAbs, abs_of_nonpos hnonpos]
        omega
      have hsub : k.natAbs - 1 + 1 = k.natAbs := by omega
      simpa only [hsub] using habs

theorem encodeDimacsLiteral_injective (n : ℕ) :
    Function.Injective (@encodeDimacsLiteral n) := by
  intro l r h
  apply Option.some.inj
  exact (decode_encodeDimacsLiteral l).symm.trans
    ((congrArg (decodeDimacsLiteral n) h).trans (decode_encodeDimacsLiteral r))

/-- Integer-literal semantics; variable indices in the assignment are zero-based. -/
def DimacsLiteralHolds (v : ℕ → Prop) (k : ℤ) : Prop :=
  (0 < k ∧ v (k.natAbs - 1)) ∨ (k < 0 ∧ ¬v (k.natAbs - 1))

theorem literalHolds_encodeDimacs {n : ℕ} (v : ℕ → Prop) (l : SignedLiteral (Fin n)) :
    LiteralHolds (fun i : Fin n => v i.val) l ↔ DimacsLiteralHolds v (encodeDimacsLiteral l) := by
  rcases l with ⟨i, b⟩
  have habs := natAbs_encodeDimacsLiteral (i, b)
  have hp := encodeDimacsLiteral_pos_iff (i, b)
  have hnz := encodeDimacsLiteral_ne_zero (i, b)
  cases b with
  | false =>
    have hnotpos : ¬0 < encodeDimacsLiteral (i, false) := by simpa using hp
    have hneg : encodeDimacsLiteral (i, false) < 0 := by omega
    simp [LiteralHolds, DimacsLiteralHolds, habs, hnotpos, hneg]
  | true =>
    have hpos : 0 < encodeDimacsLiteral (i, true) := by simpa using hp
    have hnotneg : ¬encodeDimacsLiteral (i, true) < 0 := by omega
    simp [LiteralHolds, DimacsLiteralHolds, habs, hpos, hnotneg]

def decodeDimacsClause (n : ℕ) (ks : List ℤ) : Option (List (SignedLiteral (Fin n))) :=
  ks.mapM (decodeDimacsLiteral n)

theorem decode_encodeDimacsClause {n : ℕ} (cl : List (SignedLiteral (Fin n))) :
    decodeDimacsClause n (cl.map encodeDimacsLiteral) = some cl := by
  induction cl with
  | nil => rfl
  | cons l cl ih =>
    simp [decodeDimacsClause] at ih
    simp [decodeDimacsClause, decode_encodeDimacsLiteral, ih]

end A403114
