import A403114Lean.InputCheck
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.Lex

/-! Canonical comparison of CNFs by merge sorting and adjacent duplicate removal.
The keys encode signed literals injectively; no hash or probabilistic test is used.
These are mathematical checks, not a claim that a concrete input has been checked. -/
namespace A403114

private theorem eraseReps_loop_eq {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (xs acc : List α) (a : α) :
    List.eraseRepsBy.loop (· == ·) a xs acc =
      acc.reverse ++ xs.destutter' (· ≠ ·) a := by
  induction xs generalizing a acc with
  | nil => simp [List.eraseRepsBy.loop, List.destutter'_nil]
  | cons b xs ih =>
    by_cases h : a = b
    · subst b
      simp [List.eraseRepsBy.loop, ih]
    · have hb : (a == b) = false := by simp [h]
      simp [List.eraseRepsBy.loop, h, hb, ih, List.reverse_cons,
        List.append_assoc]

theorem eraseReps_eq_destutter {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseReps = xs.destutter (· ≠ ·) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    simp [List.eraseReps, List.eraseRepsBy, List.destutter_cons', eraseReps_loop_eq]

/-- Sort once, then remove only adjacent repetitions. -/
def sortedUnique {α : Type*} [LinearOrder α] (xs : List α) : List α :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).eraseReps

private theorem sortedUnique_eq_dedup {α : Type*} [LinearOrder α] (xs : List α) :
    sortedUnique xs = (xs.mergeSort (fun a b => decide (a ≤ b))).dedup := by
  rw [sortedUnique, eraseReps_eq_destutter]
  exact (List.pairwise_mergeSort' (· ≤ ·) xs).destutter_eq_dedup

theorem mem_sortedUnique {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    x ∈ sortedUnique xs ↔ x ∈ xs := by
  rw [sortedUnique_eq_dedup]
  simp

theorem sortedUnique_nodup {α : Type*} [LinearOrder α] (xs : List α) :
    (sortedUnique xs).Nodup := by
  rw [sortedUnique_eq_dedup]
  exact List.nodup_dedup _

theorem sortedUnique_pairwise {α : Type*} [LinearOrder α] (xs : List α) :
    (sortedUnique xs).Pairwise (· ≤ ·) := by
  rw [sortedUnique_eq_dedup]
  exact (List.pairwise_mergeSort' (· ≤ ·) xs).sublist (List.dedup_sublist _)

theorem sortedUnique_eq_iff {α : Type*} [LinearOrder α] (xs ys : List α) :
    sortedUnique xs = sortedUnique ys ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  constructor
  · intro h x
    rw [← mem_sortedUnique x xs, h, mem_sortedUnique]
  · intro h
    have hp : (sortedUnique xs).Perm (sortedUnique ys) := by
      apply (List.perm_ext_iff_of_nodup (sortedUnique_nodup xs) (sortedUnique_nodup ys)).mpr
      exact fun x => (mem_sortedUnique x xs).trans ((h x).trans (mem_sortedUnique x ys).symm)
    exact hp.eq_of_pairwise' (sortedUnique_pairwise xs) (sortedUnique_pairwise ys)

/-- A literal key records both the variable index and the sign. -/
def signedLiteralKey {n : ℕ} (l : SignedLiteral (Fin n)) : ℕ :=
  2 * l.1.val + if l.2 then 1 else 0

theorem signedLiteralKey_injective {n : ℕ} :
    Function.Injective (@signedLiteralKey n) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  dsimp [signedLiteralKey] at h
  have hi : i = j := by
    apply Fin.ext
    cases b <;> cases c <;> simp at h <;> omega
  subst j
  have hb : b = c := by
    cases b <;> cases c <;> simp_all
  subst c
  rfl

/-- The canonical key of a clause keeps an empty clause and ignores literal repetitions. -/
def clauseKey {n : ℕ} (cl : List (SignedLiteral (Fin n))) : List ℕ :=
  sortedUnique (cl.map signedLiteralKey)

theorem clauseKey_eq_iff {n : ℕ} (cl d : List (SignedLiteral (Fin n))) :
    clauseKey cl = clauseKey d ↔ ∀ l, l ∈ cl ↔ l ∈ d := by
  rw [clauseKey, clauseKey, sortedUnique_eq_iff]
  constructor
  · intro h l
    have hi := h (signedLiteralKey l)
    simpa only [List.mem_map, signedLiteralKey_injective.eq_iff, exists_eq_right] using hi
  · intro h k
    simp only [List.mem_map]
    constructor
    · rintro ⟨l, hl, hk⟩
      exact ⟨l, (h l).mp hl, hk⟩
    · rintro ⟨l, hl, hk⟩
      exact ⟨l, (h l).mpr hl, hk⟩

/-- Canonical CNFs contain each distinct clause key once, in lexicographic order. -/
def cnfKey {n : ℕ} (cs : List (List (SignedLiteral (Fin n)))) : List (List ℕ) :=
  sortedUnique (cs.map clauseKey)

/-- Compare canonical clause lists instead of searching every pair of clauses. -/
def sortedCnfMatchesB {n : ℕ} (generated input : List (List (SignedLiteral (Fin n)))) : Bool :=
  decide (cnfKey generated = cnfKey input)

theorem sortedCnfMatchesB_iff {n : ℕ}
    (generated input : List (List (SignedLiteral (Fin n)))) :
    sortedCnfMatchesB generated input = true ↔ cnfMatchesB generated input = true := by
  rw [sortedCnfMatchesB, decide_eq_true_eq, cnfKey, cnfKey, sortedUnique_eq_iff,
    cnfMatchesB_iff]
  constructor
  · intro h
    constructor
    · intro cl hc
      obtain ⟨d, hd, he⟩ := List.mem_map.mp ((h (clauseKey cl)).mp
        (List.mem_map.mpr ⟨cl, hc, rfl⟩))
      exact ⟨d, hd, (clauseKey_eq_iff cl d).mp he.symm⟩
    · intro d hd
      obtain ⟨cl, hc, he⟩ := List.mem_map.mp ((h (clauseKey d)).mpr
        (List.mem_map.mpr ⟨d, hd, rfl⟩))
      exact ⟨cl, hc, (clauseKey_eq_iff cl d).mp he⟩
  · rintro ⟨hf, hb⟩ k
    constructor
    · rintro hk
      obtain ⟨cl, hc, rfl⟩ := List.mem_map.mp hk
      obtain ⟨d, hd, he⟩ := hf cl hc
      exact List.mem_map.mpr ⟨d, hd, ((clauseKey_eq_iff cl d).mpr he).symm⟩
    · rintro hk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
      obtain ⟨cl, hc, he⟩ := hb d hd
      exact List.mem_map.mpr ⟨cl, hc, (clauseKey_eq_iff cl d).mpr he⟩

/-- Equality of the Boolean answers allows replacing the reference comparison. -/
theorem sortedCnfMatchesB_eq {n : ℕ}
    (generated input : List (List (SignedLiteral (Fin n)))) :
    sortedCnfMatchesB generated input = cnfMatchesB generated input := by
  apply Bool.eq_iff_iff.mpr
  exact sortedCnfMatchesB_iff generated input

/-- Decode first, then compare canonical clause lists; malformed input is rejected. -/
def sortedCheckedTwentyTokensB {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (tokens : List ℤ) : Bool :=
  match decodeDimacsTokens n tokens with
  | none => false
  | some input => sortedCnfMatchesB (numberedClauseList c order e) input

/-- The sorted token check has exactly the same acceptance condition as the reference check. -/
theorem sortedCheckedTwentyTokensB_eq {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (tokens : List ℤ) :
    sortedCheckedTwentyTokensB c order e tokens = checkedTwentyTokensB c order e tokens := by
  cases hd : decodeDimacsTokens n tokens with
  | none => simp [sortedCheckedTwentyTokensB, checkedTwentyTokensB, hd]
  | some input =>
    simp only [sortedCheckedTwentyTokensB, checkedTwentyTokensB, hd, matchingTwentyInputB]
    exact sortedCnfMatchesB_eq _ _

/-- Canonical comparison gives the original decoding-and-matching interface. -/
theorem sortedCheckedTwentyTokensB_iff {n : ℕ} (c : TwentyConditions)
    (order : List (ReducedBlockIndex c)) (e : ReducedTwentyVariable c ≃ Fin n)
    (tokens : List ℤ) :
    sortedCheckedTwentyTokensB c order e tokens = true ↔
      ∃ input, decodeDimacsTokens n tokens = some input ∧
        MatchesNumberedTwentyCNF c order e input := by
  rw [sortedCheckedTwentyTokensB_eq]
  exact checkedTwentyTokensB_iff c order e tokens

end A403114
