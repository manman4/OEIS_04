import A403114Lean.DimacsLiterals
import A403114Lean.NumberedTwentyInput

/-! Decode integer clause lists into typed literals and preserve their models.
The input is a list of already separated clauses, not a text-file parser. -/
namespace A403114

private theorem mapM_reconstruct {α β : Type*} (f : α → Option β) (g : β → α)
    (hf : ∀ a b, f a = some b → g b = a) (as : List α) :
    ∀ bs, as.mapM f = some bs → bs.map g = as := by
  induction as with
  | nil =>
    intro bs h
    have he : [] = bs := by simpa using h
    subst bs
    rfl
  | cons a as ih =>
    intro bs h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases has : as.mapM f with
      | none => simp [ha, has] at h
      | some tail =>
        have he : b :: tail = bs := by simpa [ha, has] using h
        rw [← he, List.map_cons, hf a b ha, ih tail has]

/-- Every accepted integer clause is exactly the encoding of its decoded clause. -/
theorem encode_decodeDimacsClause {n : ℕ} (ks : List ℤ)
    (cl : List (SignedLiteral (Fin n))) (h : decodeDimacsClause n ks = some cl) :
    cl.map encodeDimacsLiteral = ks :=
  mapM_reconstruct (decodeDimacsLiteral n) encodeDimacsLiteral
    (fun k l => encode_decodeDimacsLiteral k l) ks cl h


/-- Every literal of an accepted clause is nonzero and within the declared range. -/
theorem decodedDimacsClause_valid {n : ℕ} (ks : List ℤ)
    (cl : List (SignedLiteral (Fin n))) (h : decodeDimacsClause n ks = some cl)
    (k : ℤ) (hk : k ∈ ks) : k ≠ 0 ∧ k.natAbs ≤ n := by
  have he := encode_decodeDimacsClause ks cl h
  rw [← he] at hk
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hk
  refine ⟨encodeDimacsLiteral_ne_zero l, ?_⟩
  rw [natAbs_encodeDimacsLiteral]
  exact Nat.succ_le_of_lt l.1.isLt

def encodeDimacsCNF {n : ℕ} (cs : List (List (SignedLiteral (Fin n)))) : List (List ℤ) :=
  cs.map (fun cl => cl.map encodeDimacsLiteral)

def decodeDimacsCNF (n : ℕ) (raw : List (List ℤ)) :
    Option (List (List (SignedLiteral (Fin n)))) := raw.mapM (decodeDimacsClause n)

theorem encode_decodeDimacsCNF {n : ℕ} (raw : List (List ℤ))
    (cs : List (List (SignedLiteral (Fin n)))) (h : decodeDimacsCNF n raw = some cs) :
    encodeDimacsCNF cs = raw :=
  mapM_reconstruct (decodeDimacsClause n) (fun cl => cl.map encodeDimacsLiteral)
    (fun ks cl => encode_decodeDimacsClause ks cl) raw cs h

theorem decode_encodeDimacsCNF {n : ℕ} (cs : List (List (SignedLiteral (Fin n)))) :
    decodeDimacsCNF n (encodeDimacsCNF cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons cl cs ih =>
    simp [decodeDimacsCNF, encodeDimacsCNF] at ih
    simp [decodeDimacsCNF, encodeDimacsCNF, decode_encodeDimacsClause, ih]

/-- A zero token is a clause delimiter, so it cannot occur inside an accepted clause. -/
theorem decodeDimacsClause_zero_rejected (n : ℕ) (ks : List ℤ) (hz : 0 ∈ ks) :
    decodeDimacsClause n ks = none := by
  cases h : decodeDimacsClause n ks with
  | none => rfl
  | some cl =>
    have he := encode_decodeDimacsClause ks cl h
    have hm : 0 ∈ cl.map encodeDimacsLiteral := by rwa [he]
    obtain ⟨l, _, hl⟩ := List.mem_map.mp hm
    exact False.elim (encodeDimacsLiteral_ne_zero l hl)

def DimacsClauseHolds (v : ℕ → Prop) (ks : List ℤ) : Prop :=
  ∃ k ∈ ks, DimacsLiteralHolds v k

def DimacsCNFHolds (v : ℕ → Prop) (raw : List (List ℤ)) : Prop :=
  ∀ ks ∈ raw, DimacsClauseHolds v ks

theorem dimacsClauseHolds_encode {n : ℕ} (v : ℕ → Prop)
    (cl : List (SignedLiteral (Fin n))) :
    DimacsClauseHolds v (cl.map encodeDimacsLiteral) ↔
      ClauseHolds (fun i : Fin n => v i.val) cl := by
  constructor
  · rintro ⟨k, hk, hh⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    exact ⟨l, hl, (literalHolds_encodeDimacs v l).mpr hh⟩
  · rintro ⟨l, hl, hh⟩
    exact ⟨encodeDimacsLiteral l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (literalHolds_encodeDimacs v l).mp hh⟩

theorem dimacsCNFHolds_encode {n : ℕ} (v : ℕ → Prop)
    (cs : List (List (SignedLiteral (Fin n)))) :
    DimacsCNFHolds v (encodeDimacsCNF cs) ↔ CNFHolds (fun i : Fin n => v i.val) cs := by
  constructor
  · intro h cl hc
    exact (dimacsClauseHolds_encode v cl).mp
      (h _ (List.mem_map.mpr ⟨cl, hc, rfl⟩))
  · intro h ks hk
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.mp hk
    exact (dimacsClauseHolds_encode v cl).mpr (h cl hc)

/-- Extend a finite assignment without changing any of its declared variables. -/
def extendDimacsAssignment {n : ℕ} (v : Fin n → Prop) (k : ℕ) : Prop :=
  if h : k < n then v ⟨k, h⟩ else False

theorem extendDimacsAssignment_val {n : ℕ} (v : Fin n → Prop) (i : Fin n) :
    extendDimacsAssignment v i.val ↔ v i := by
  simp [extendDimacsAssignment, i.isLt]

theorem encodedDimacsCNF_equisatisfiable {n : ℕ} (cs : List (List (SignedLiteral (Fin n)))) :
    (∃ v : ℕ → Prop, DimacsCNFHolds v (encodeDimacsCNF cs)) ↔
      ∃ w : Fin n → Prop, CNFHolds w cs := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i => v i.val, (dimacsCNFHolds_encode v cs).mp hv⟩
  · rintro ⟨w, hw⟩
    refine ⟨extendDimacsAssignment w, (dimacsCNFHolds_encode _ cs).mpr ?_⟩
    have he : (fun i : Fin n => extendDimacsAssignment w i.val) = w := by
      funext i
      exact propext (extendDimacsAssignment_val w i)
    rw [he]
    exact hw

theorem decodedDimacsCNF_equisatisfiable {n : ℕ} (raw : List (List ℤ))
    (cs : List (List (SignedLiteral (Fin n)))) (h : decodeDimacsCNF n raw = some cs) :
    (∃ v : ℕ → Prop, DimacsCNFHolds v raw) ↔ ∃ w : Fin n → Prop, CNFHolds w cs := by
  rw [← encode_decodeDimacsCNF raw cs h]
  exact encodedDimacsCNF_equisatisfiable cs

/-- Integer input can supply the finite obstruction after successful decoding and matching. -/
theorem first_twenty_eight_of_decoded_dimacs {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16) (n : Fin m → ℕ)
    (e : ∀ i, ReducedTwentyVariable (@extractedConditions (R16 i) (D16 i)) ≃ Fin (n i))
    (raw : Fin m → List (List ℤ)) (input : ∀ i, List (List (SignedLiteral (Fin (n i)))))
    (hdecode : ∀ i, decodeDimacsCNF (n i) (raw i) = some (input i))
    (hmatch : ∀ i, MatchesNumberedTwentyCNF (@extractedConditions (R16 i) (D16 i))
      (allReducedBlocks (@extractedConditions (R16 i) (D16 i))) (e i) (input i))
    (hunsat : ∀ i, ¬∃ v : ℕ → Prop, DimacsCNFHolds v (raw i)) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  apply first_twenty_eight_of_canonical_matching_input R12 D12 parts12 hcomplete12 hchecked12
    R16 D16 hcomplete16 n e input hmatch
  intro i hv
  exact hunsat i ((decodedDimacsCNF_equisatisfiable (raw i) (input i) (hdecode i)).mpr hv)

end A403114
