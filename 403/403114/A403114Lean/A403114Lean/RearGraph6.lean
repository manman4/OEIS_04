import A403114Lean.RearCases

/-! Decode the two stored graph6 lines and identify their graphs with `rearCase`.
This decoder accepts exactly a header-free order-16 line, without its newline.
It checks the length, order byte and printable six-bit alphabet. The 120 edge
bits fill 20 bytes, so there is no padding. Catalogue completeness is separate.
Format: https://users.cecs.anu.edu.au/~bdm/data/formats.txt. -/
namespace A403114

/-- Character codes of an input line; non-ASCII characters fail validation. -/
def graph6Codes (s : String) : List ℕ := s.toList.map Char.toNat

/-- The order byte is 16 + 63, followed by exactly twenty six-bit characters. -/
def graph6Valid16B (cs : List ℕ) : Bool :=
  decide (cs.length = 21) && (decide (cs.head? = some 79) &&
    cs.all (fun c => decide (63 ≤ c ∧ c ≤ 126)))

theorem graph6Valid16B_iff (cs : List ℕ) : graph6Valid16B cs = true ↔
    cs.length = 21 ∧ cs.head? = some 79 ∧ ∀ c ∈ cs, 63 ≤ c ∧ c ≤ 126 := by
  simp [graph6Valid16B]

/-- Column-by-column upper-triangle order (0,1), (0,2), (1,2), and so on. -/
def graph6Index16 (v w : Fin 16) : ℕ :=
  let i := min v.val w.val
  let j := max v.val w.val
  j * (j - 1) / 2 + i

theorem graph6Index16_lt : ∀ v w : Fin 16, v ≠ w → graph6Index16 v w < 120 := by
  decide +kernel

/-- The first bit of each six-bit character is its most significant bit. -/
def graph6Bit16 (cs : List ℕ) (i : ℕ) : Bool :=
  (cs[i / 6 + 1]?.getD 63 - 63).testBit (5 - i % 6)

theorem graph6_edge_positions (v w : Fin 16) (h : v ≠ w) :
    1 ≤ graph6Index16 v w / 6 + 1 ∧ graph6Index16 v w / 6 + 1 < 21 ∧
      5 - graph6Index16 v w % 6 < 6 := by
  have hi := graph6Index16_lt v w h
  have hm := Nat.mod_lt (graph6Index16 v w) (by decide : 0 < 6)
  omega

/-- Symmetric interpretation of the payload, with no loops. -/
def graph6Graph16 (cs : List ℕ) : SimpleGraph (Fin 16) where
  Adj v w := v ≠ w ∧ graph6Bit16 cs (graph6Index16 v w) = true
  symm v w h := ⟨h.1.symm, by
    simpa only [graph6Index16, Nat.min_comm, Nat.max_comm] using h.2⟩
  loopless v h := h.1 rfl

instance (cs : List ℕ) : DecidableRel (graph6Graph16 cs).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- Malformed, extended-order, header-prefixed and newline-terminated inputs are rejected. -/
def decodeGraph6_16 (s : String) : Option (SimpleGraph (Fin 16)) :=
  let cs := graph6Codes s
  if graph6Valid16B cs then some (graph6Graph16 cs) else none

/-- Successful decoding includes validation and identifies the resulting graph. -/
theorem decodeGraph6_16_eq_some_iff (s : String) (G : SimpleGraph (Fin 16)) :
    decodeGraph6_16 s = some G ↔
      graph6Valid16B (graph6Codes s) = true ∧ graph6Graph16 (graph6Codes s) = G := by
  by_cases h : graph6Valid16B (graph6Codes s) = true
  · simp [decodeGraph6_16, h]
  · simp [decodeGraph6_16, h]

/-- A failed grammar check returns no graph. -/
theorem decodeGraph6_16_eq_none_iff (s : String) :
    decodeGraph6_16 s = none ↔ graph6Valid16B (graph6Codes s) = false := by
  cases h : graph6Valid16B (graph6Codes s) <;> simp [decodeGraph6_16, h]

/-- The two order-16 catalogue lines, without their line terminators. -/
def rearGraph6Line (k : Fin 2) : String :=
  if k = 0 then "OsHHirKdlp[IFVI|KpqfR" else "Ov?IXZIhlRWjUXL[iphst"

/-- Both literal strings satisfy the strict order-16 graph6 grammar. -/
theorem rearGraph6Line_valid : ∀ k : Fin 2,
    graph6Valid16B (graph6Codes (rearGraph6Line k)) = true := by
  decide +kernel

/-- Check every adjacency decision of the actual strings against the stored masks. -/
theorem rearGraph6Line_adj : ∀ k : Fin 2, ∀ v w : Fin 16,
    (graph6Graph16 (graph6Codes (rearGraph6Line k))).Adj v w ↔ (rearCase k).Adj v w := by
  decide +kernel

/-- The graph objects agree, including every labelled adjacency. -/
theorem rearGraph6Line_graph (k : Fin 2) :
    graph6Graph16 (graph6Codes (rearGraph6Line k)) = rearCase k := by
  ext v w
  exact rearGraph6Line_adj k v w

/-- Closed decoding result: no conversion-correctness hypothesis is assumed. -/
theorem decode_rearGraph6Line (k : Fin 2) :
    decodeGraph6_16 (rearGraph6Line k) = some (rearCase k) :=
  (decodeGraph6_16_eq_some_iff _ _).mpr ⟨rearGraph6Line_valid k, rearGraph6Line_graph k⟩

/-- Every successfully decoded graph from these lines has no homogeneous four-set. -/
theorem decoded_rearGraph6Line_no_four (k : Fin 2) (G : SimpleGraph (Fin 16))
    (hd : decodeGraph6_16 (rearGraph6Line k) = some G)
    (s : Finset (Fin 16)) (hs : s.card = 4) : ¬Homogeneous G (s : Set (Fin 16)) := by
  have he : rearCase k = G := Option.some.inj ((decode_rearGraph6Line k).symm.trans hd)
  rw [← he]
  exact rearCase_no_homogeneous_four k s hs

/-- Construct the graph6 edge order directly by its columns. -/
def graph6EdgeOrder16 : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap (fun j =>
    (List.finRange j.val).map (fun i => (⟨i.val, lt_trans i.isLt j.isLt⟩, j)))

theorem graph6EdgeOrder16_length : graph6EdgeOrder16.length = 120 := by
  decide +kernel

/-- Every upper-triangle pair is found at the index used by the decoder. -/
theorem graph6EdgeOrder16_index : ∀ v w : Fin 16, v < w →
    graph6EdgeOrder16[graph6Index16 v w]? = some (v, w) := by
  decide +kernel

/-- The two labelled graph families agree, so the completeness assumptions are equivalent. -/
theorem rearCatalogueComplete_graph6_iff :
    RearCatalogueComplete (fun k => graph6Graph16 (graph6Codes (rearGraph6Line k))) ↔
      RearCatalogueComplete rearCase := by
  have h : (fun k => graph6Graph16 (graph6Codes (rearGraph6Line k))) = rearCase :=
    funext rearGraph6Line_graph
  rw [h]

end A403114
