import A401266Lean.PairMasks

/-! Two ways to enumerate the unused pairs of a numbered side: retaining
two-subsets, or scanning all masks and retaining those of weight two. -/

namespace A401266Lean.RouteSelections
open Finset IndexMasks

def freePair (H : Family) (p : Points) : Prop := ∀ e ∈ H, ¬ p ⊆ e

noncomputable section
open scoped Classical

def byPairs (H : Family) (pairs : List Points) :=
  pairs.filter fun p => decide (freePair H p)

def byNumber (H : Family) (w : ℕ) :=
  ((List.range (2^w)).filter fun n =>
    decide ((bits w n).card = 2 ∧ freePair H (bits w n))).map (bits w)

theorem byPairs_spec {w : ℕ} {pairs : List Points} (H : Family)
    (nd : pairs.Nodup) (allPairs : pairs.toFinset = (range w).powersetCard 2) :
    (byPairs H pairs).Nodup ∧ (byPairs H pairs).toFinset = unused H (range w) := by
  refine ⟨nd.filter _,?_⟩
  ext p
  simp only [byPairs,List.toFinset_filter,allPairs,unused,mem_filter,decide_eq_true_eq,freePair]

theorem byNumber_spec (H : Family) (w : ℕ) :
    (byNumber H w).Nodup ∧ (byNumber H w).toFinset = unused H (range w) := by
  have inv (n : ℕ) : mask (bits w n) = n := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [read,mem_bits]
  constructor
  · apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro i _ j _ e
    simpa only [inv] using congrArg mask e
  · ext p
    simp only [byNumber,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_range,
      decide_eq_true_eq,unused,mem_filter,mem_powersetCard,freePair]
    constructor
    · rintro ⟨n,⟨lt,two,free⟩,rfl⟩
      refine ⟨⟨?_,two⟩,free⟩
      intro i hi
      rw [mem_range]
      by_contra! bad
      have off := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) bad))
      exact Bool.false_ne_true (off.symm.trans (mem_bits.mp hi))
    · rintro ⟨⟨sub,two⟩,free⟩
      have e : bits w (mask p) = p := by ext; simp [mem_bits,read]
      exact ⟨mask p,⟨fits sub,by rw [e]; exact ⟨two,free⟩⟩,e⟩

end
end A401266Lean.RouteSelections
