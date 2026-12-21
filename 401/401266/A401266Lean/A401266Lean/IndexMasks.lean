import A401266Lean.Pairs

/-! Encode a finite set of bit positions as a sum of distinct powers of two. No fixed machine width is assumed until the range bound is supplied. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IndexMasks

def mask (S : Points) : ℕ := ∑ i ∈ S, 2^i

theorem read (S : Points) (i : ℕ) : (mask S).testBit i = decide (i ∈ S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases em : S = ∅
    · simp [em,mask]
    let k := S.max' (nonempty_iff_ne_empty.mpr em)
    have hk : k ∈ S := max'_mem _ _
    have recu := ih _ (erase_ssubset hk)
    have bound : mask (S.erase k) < 2^k := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [recu,decide_eq_false_iff_not]
      intro m
      exact (mem_erase.mp m).1 (le_antisymm (le_max' S _ (mem_erase.mp m).2) hj)
    have eq : mask S = 2^k ||| mask (S.erase k) := by
      have sum : mask S = 2^k + mask (S.erase k) := by
        unfold mask
        exact (sum_erase_add _ _ hk).symm.trans (Nat.add_comm _ _)
      rw [sum]
      simpa using Nat.two_pow_add_eq_or_of_lt bound 1
    rw [eq,Nat.testBit_or,Nat.testBit_two_pow,recu]
    by_cases ki : k = i
    · subst i; simp [hk]
    · simp [ki,Ne.symm ki]

theorem fits (sub : T ⊆ range x) : mask T < 2^x := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [read,decide_eq_false_iff_not]
  exact fun m => (mem_range.mp (sub m)).not_ge hi

theorem decode (sub : T ⊆ range x) :
    ((range x).filter fun i => (mask T).testBit i) = T := by
  ext i
  simp only [mem_filter,read,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem intersection (T U : Points) : mask (T ∩ U) = mask T &&& mask U := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and,read]

theorem union (T U : Points) : mask (T ∪ U) = mask T ||| mask U := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_or,read]

theorem injective : Function.Injective mask := by
  intro S T eq
  ext i
  have t := congrArg (fun m : ℕ => m.testBit i) eq
  simpa [read] using t

end IndexMasks

end A401266Lean
