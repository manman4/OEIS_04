import A403114Lean.DimacsTwentyInput

/-! Split an integer token stream at zero clause terminators.
The parser preserves empty clauses and rejects a final unterminated clause.
Text lexing, headers and comments remain outside this integer-level interface. -/
namespace A403114

/-- Append a zero terminator to each clause. -/
def serializeDimacsClauses : List (List ℤ) → List ℤ
  | [] => []
  | cl :: cs => cl ++ 0 :: serializeDimacsClauses cs

/-- Read a token stream from its recursively parsed suffix. -/
def parseDimacsTokens : List ℤ → Option (List (List ℤ))
  | [] => some []
  | k :: ks =>
    if k = 0 then (parseDimacsTokens ks).map (fun cs => [] :: cs)
    else match parseDimacsTokens ks with
      | none => none
      | some [] => none
      | some (cl :: cs) => some ((k :: cl) :: cs)

/-- A zero-free clause prefix followed by a terminator is reconstructed exactly. -/
theorem parseDimacsTokens_clause_prefix (cl : List ℤ) (hz : 0 ∉ cl) (rest : List ℤ) :
    parseDimacsTokens (cl ++ 0 :: rest) =
      (parseDimacsTokens rest).map (fun cs => cl :: cs) := by
  induction cl with
  | nil => simp [parseDimacsTokens]
  | cons k cl ih =>
    have hk : k ≠ 0 := by
      intro h
      subst k
      exact hz (by simp)
    have hcl : 0 ∉ cl := fun h => hz (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, parseDimacsTokens, if_neg hk, ih hcl]
    cases h : parseDimacsTokens rest <;> rfl

/-- Every well-formed clause list survives serialization and parsing. -/
theorem parse_serializeDimacsClauses (cs : List (List ℤ))
    (hz : ∀ cl ∈ cs, 0 ∉ cl) : parseDimacsTokens (serializeDimacsClauses cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons cl cs ih =>
    rw [serializeDimacsClauses, parseDimacsTokens_clause_prefix cl (hz cl (by simp))]
    rw [ih (fun d hd => hz d (List.mem_cons_of_mem _ hd))]
    rfl

/-- Successful parsing loses no token and leaves no terminator inside a clause. -/
theorem parseDimacsTokens_sound (tokens : List ℤ) :
    ∀ cs, parseDimacsTokens tokens = some cs →
      serializeDimacsClauses cs = tokens ∧ ∀ cl ∈ cs, 0 ∉ cl := by
  induction tokens with
  | nil =>
    intro cs h
    have he : [] = cs := by simpa [parseDimacsTokens] using h
    subst cs
    simp [serializeDimacsClauses]
  | cons k tokens ih =>
    intro cs h
    by_cases hk : k = 0
    · subst k
      cases hp : parseDimacsTokens tokens with
      | none => simp [parseDimacsTokens, hp] at h
      | some tail =>
        have he : [] :: tail = cs := by simpa [parseDimacsTokens, hp] using h
        subst cs
        obtain ⟨hserial, hzero⟩ := ih tail hp
        refine ⟨?_, ?_⟩
        · simp [serializeDimacsClauses, hserial]
        · intro cl hc
          rcases List.mem_cons.mp hc with he | hc
          · subst cl
            simp
          · exact hzero cl hc
    · cases hp : parseDimacsTokens tokens with
      | none => simp [parseDimacsTokens, hk, hp] at h
      | some tail =>
        cases tail with
        | nil => simp [parseDimacsTokens, hk, hp] at h
        | cons cl tail =>
          have he : (k :: cl) :: tail = cs := by simpa [parseDimacsTokens, hk, hp] using h
          subst cs
          obtain ⟨hserial, hzero⟩ := ih (cl :: tail) hp
          refine ⟨?_, ?_⟩
          · change k :: (cl ++ 0 :: serializeDimacsClauses tail) = k :: tokens
            exact congrArg (List.cons k) hserial
          · intro d hd
            rcases List.mem_cons.mp hd with he | hd
            · subst d
              simp only [List.mem_cons, not_or]
              exact ⟨Ne.symm hk, hzero cl (by simp)⟩
            · exact hzero d (List.mem_cons_of_mem _ hd)

/-- This characterizes the accepted format, including empty token streams and clauses. -/
theorem parseDimacsTokens_accepts_iff (tokens : List ℤ) :
    (∃ cs, parseDimacsTokens tokens = some cs) ↔
      ∃ cs, (∀ cl ∈ cs, 0 ∉ cl) ∧ serializeDimacsClauses cs = tokens := by
  constructor
  · rintro ⟨cs, hc⟩
    obtain ⟨he, hz⟩ := parseDimacsTokens_sound tokens cs hc
    exact ⟨cs, hz, he⟩
  · rintro ⟨cs, hz, rfl⟩
    exact ⟨cs, parse_serializeDimacsClauses cs hz⟩

/-- Invalid token streams are not classified as unsatisfiable CNFs. -/
def DimacsTokensUnsat (tokens : List ℤ) : Prop :=
  ∃ raw, parseDimacsTokens tokens = some raw ∧ ¬∃ v : ℕ → Prop, DimacsCNFHolds v raw

theorem dimacsTokensUnsat_iff (tokens : List ℤ) (raw : List (List ℤ))
    (h : parseDimacsTokens tokens = some raw) :
    DimacsTokensUnsat tokens ↔ ¬∃ v : ℕ → Prop, DimacsCNFHolds v raw := by
  constructor
  · rintro ⟨other, ho, hu⟩
    have he : other = raw := Option.some.inj (ho.symm.trans h)
    subst other
    exact hu
  · intro hu
    exact ⟨raw, h, hu⟩

def decodeDimacsTokens (n : ℕ) (tokens : List ℤ) :
    Option (List (List (SignedLiteral (Fin n)))) :=
  (parseDimacsTokens tokens).bind (decodeDimacsCNF n)

theorem decodeDimacsTokens_success {n : ℕ} (tokens : List ℤ)
    (input : List (List (SignedLiteral (Fin n))))
    (h : decodeDimacsTokens n tokens = some input) :
    ∃ raw, parseDimacsTokens tokens = some raw ∧ decodeDimacsCNF n raw = some input := by
  cases hp : parseDimacsTokens tokens with
  | none => simp [decodeDimacsTokens, hp] at h
  | some raw => exact ⟨raw, rfl, by simpa [decodeDimacsTokens, hp] using h⟩

/-- Serializing a typed CNF produces a token stream accepted by the decoder. -/
theorem decode_serialized_encodedDimacsCNF {n : ℕ}
    (cs : List (List (SignedLiteral (Fin n)))) :
    decodeDimacsTokens n (serializeDimacsClauses (encodeDimacsCNF cs)) = some cs := by
  have hz : ∀ ks ∈ encodeDimacsCNF cs, 0 ∉ ks := by
    intro ks hk
    obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hk
    intro hzero
    obtain ⟨l, _, hl⟩ := List.mem_map.mp hzero
    exact encodeDimacsLiteral_ne_zero l hl
  unfold decodeDimacsTokens
  rw [parse_serializeDimacsClauses _ hz]
  exact decode_encodeDimacsCNF cs

/-- Every accepted stream is exactly the encoding of the decoded typed CNF. -/
theorem serialize_encoded_decodedDimacsTokens {n : ℕ} (tokens : List ℤ)
    (input : List (List (SignedLiteral (Fin n))))
    (h : decodeDimacsTokens n tokens = some input) :
    serializeDimacsClauses (encodeDimacsCNF input) = tokens := by
  obtain ⟨raw, hp, hd⟩ := decodeDimacsTokens_success tokens input h
  rw [encode_decodeDimacsCNF raw input hd]
  exact (parseDimacsTokens_sound tokens raw hp).1

/-- Accepted streams are exactly serialized typed CNFs of the declared variable range. -/
theorem decodeDimacsTokens_accepts_iff (n : ℕ) (tokens : List ℤ) :
    (∃ input, decodeDimacsTokens n tokens = some input) ↔
      ∃ input : List (List (SignedLiteral (Fin n))),
        serializeDimacsClauses (encodeDimacsCNF input) = tokens := by
  constructor
  · rintro ⟨input, hd⟩
    exact ⟨input, serialize_encoded_decodedDimacsTokens tokens input hd⟩
  · rintro ⟨input, rfl⟩
    exact ⟨input, decode_serialized_encodedDimacsCNF input⟩

/-- The zero-terminated token interface reaches the same reported values. -/
theorem first_twenty_eight_of_dimacs_tokens {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16) (n : Fin m → ℕ)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R16 i) (D16 i)) ≃ Fin (n i))
    (tokens : Fin m → List ℤ) (input : ∀ i, List (List (SignedLiteral (Fin (n i)))))
    (hdecode : ∀ i, decodeDimacsTokens (n i) (tokens i) = some (input i))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (allReducedBlocks (@extractedConditions (R16 i) (D16 i))) (e i) (input i))
    (hunsat : ∀ i, DimacsTokensUnsat (tokens i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  classical
  have hex : ∀ i, ∃ raw, parseDimacsTokens (tokens i) = some raw ∧
      decodeDimacsCNF (n i) raw = some (input i) :=
    fun i => decodeDimacsTokens_success (tokens i) (input i) (hdecode i)
  choose raw hparse hdecoded using hex
  apply first_twenty_eight_of_decoded_dimacs R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 n e raw input hdecoded hmatch
  intro i
  exact (dimacsTokensUnsat_iff (tokens i) (raw i) (hparse i)).mp (hunsat i)

end A403114
