import A401266Lean.MaskIndexing
import A401266Lean.PairCompletion

/-! The row generator adds pair masks arithmetically. Each carry loses at
least one set bit. Equality therefore characterizes a matching. -/

namespace A401266Lean.IndexMasks
open Finset

variable {X : Points} {M : Family} {w : ℕ}

private theorem add_one_bit (S : Points) (i : ℕ) :
    ∃ U : Points, mask U = 2^i + mask S ∧ U.card ≤ S.card + 1 ∧
      (U.card = S.card + 1 → i ∉ S ∧ U = insert i S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hi : i ∈ S
    · obtain ⟨U,eq,sz,_⟩ := ih _ (erase_ssubset hi) (i+1)
      have less := card_lt_card (erase_ssubset hi)
      refine ⟨U,?_,by omega,by omega⟩
      have split : mask S = 2^i + mask (S.erase i) := by
        unfold mask
        exact (sum_erase_add _ _ hi).symm.trans (Nat.add_comm _ _)
      rw [eq,split,pow_succ]
      omega
    · exact ⟨insert i S,by simp [mask,hi],by simp [hi],fun _ => ⟨hi,rfl⟩⟩

private theorem normalize_sum (sub : ∀ p ∈ M, p ⊆ X) (two : ∀ p ∈ M, p.card = 2) :
    ∃ U : Points, mask U = ∑ p ∈ M, mask p ∧ U.card ≤ 2 * M.card ∧
      (U.card = 2 * M.card → PairsOn X M) := by
  induction M using Finset.induction_on with
  | empty =>
    exact ⟨∅,by simp [mask],by simp,fun _ => ⟨by simp,by simp,by simp⟩⟩
  | @insert p M fresh ih =>
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (two p (mem_insert_self _ _))
    obtain ⟨S,hs,cs,full⟩ := ih (fun t ht => sub t (mem_insert_of_mem ht))
      (fun t ht => two t (mem_insert_of_mem ht))
    obtain ⟨T,ht,ct,ft⟩ := add_one_bit S j
    obtain ⟨U,hu,cu,fu⟩ := add_one_bit T i
    rw [card_insert_of_notMem fresh]
    refine ⟨U,?_,by omega,?_⟩
    · have pair : mask {i,j} = 2^i + 2^j := by simp [mask,ne]
      rw [sum_insert fresh,pair,hu,ht,hs,add_assoc]
    intro eq
    have g := full (by omega)
    have e : S = M.biUnion id := by
      apply injective
      rw [hs]
      simp only [mask, sum_biUnion g.sep, id_eq]
    obtain ⟨hj,rfl⟩ := ft (by omega)
    have hi := (fu (by omega)).1
    have away (q : Points) (hq : q ∈ M) : Disjoint ({i,j} : Points) q := by
      refine disjoint_left.mpr fun z hz hqz => ?_
      have m : z ∈ S := e.symm ▸ (show z ∈ M.biUnion id from mem_biUnion.mpr ⟨q,hq,hqz⟩)
      rcases mem_insert.mp hz with rfl|hz
      · exact hi (mem_insert_of_mem m)
      · exact hj ((mem_singleton.mp hz) ▸ m)
    refine ⟨sub,two,?_⟩
    intro p hp q hq diff
    rcases mem_insert.mp hp with rfl|hp
    · exact away q ((mem_insert.mp hq).resolve_left diff.symm)
    rcases mem_insert.mp hq with rfl|hq
    · exact (away p hp).symm
    exact g.sep hp hq diff

theorem matching_mask (g : PairsOn X M) :
    ∑ p ∈ M, mask p = mask (M.biUnion id) := by
  simp only [mask, sum_biUnion g.sep, id_eq]

/-- Counting even just the low w bits suffices. Carries out of the range
cannot make an overlapping family pass. -/
theorem pair_sum_iff (bound : X ⊆ range w) (sub : ∀ p ∈ M, p ⊆ X)
    (two : ∀ p ∈ M, p.card = 2) :
    ((range w).filter fun i => (∑ p ∈ M, mask p).testBit i).card = 2 * M.card ↔
      PairsOn X M := by
  constructor
  · intro cnt
    obtain ⟨U,eq,sz,full⟩ := normalize_sum sub two
    rw [← eq] at cnt
    have incl : ((range w).filter fun i => (mask U).testBit i) ⊆ U := by
      intro i hi
      simpa [read] using (mem_filter.mp hi).2
    exact full (le_antisymm sz (cnt ▸ card_le_card incl))
  · intro g
    rw [matching_mask g,decode (g.union_sub.trans bound),g.union_card,Nat.mul_comm]

/-- The width is a lower bound only. Include every possible carry bit,
as in the population count of an arbitrary-precision nonnegative integer. -/
def bits (w n : ℕ) := (range (max w n)).filter fun i => n.testBit i

theorem mem_bits {i n : ℕ} : i ∈ bits w n ↔ n.testBit i = true := by
  rw [bits,mem_filter,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra! bad
  have lt : n < 2^i := lt_of_le_of_lt ((le_max_right w n).trans bad) (Nat.lt_two_pow_self)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lt).symm.trans h)

theorem full_pair_sum_iff (bound : X ⊆ range w) (sub : ∀ p ∈ M, p ⊆ X)
    (two : ∀ p ∈ M, p.card = 2) :
    (bits w (∑ p ∈ M, mask p)).card = 2 * M.card ↔ PairsOn X M :=
  pair_sum_iff (bound.trans (range_mono (le_max_left _ _))) sub two

theorem available (g : PairsOn X M) (i : ℕ) :
    (∑ p ∈ M, mask p).testBit i = false ↔ i ∉ M.biUnion id := by
  simp [matching_mask g,read]

end A401266Lean.IndexMasks
