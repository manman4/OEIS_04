import A404254Lean.Mask

/-! Subtracting one and clearing the least set bit. -/
namespace A404254Lean.Mask
open Finset
variable {n x i : ℕ}

theorem borrow_bit (p : 0 < x) :
    (x-1).testBit i = x.testBit i ↔ ∃ j < i, x.testBit j = true := by
  induction i generalizing x with
  | zero =>
    simp only [Nat.testBit_zero,decide_eq_decide]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ]
    by_cases a : x % 2 = 1
    · rw [show (x-1)/2 = x/2 by omega]
      exact iff_of_true rfl ⟨0,by omega,by simp [Nat.testBit_zero,a]⟩
    rw [show (x-1)/2 = x/2-1 by omega,ih (by omega)]
    constructor
    · rintro ⟨j,b,c⟩
      exact ⟨j+1,by omega,by rwa [Nat.testBit_succ]⟩
    · rintro ⟨_|j,b,c⟩
      · simp [Nat.testBit_zero,a] at c
      · exact ⟨j,by omega,by rwa [Nat.testBit_succ] at c⟩

theorem bit_nonempty (h : x < 2^n) (p : 0 < x) : (bits n x).Nonempty := by
  obtain ⟨j,_,e⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 0) (x := x) (by simpa using p)
  exact ⟨j,bit_mem.mpr ⟨bit_range h e,e⟩⟩

theorem clear_min (h : x < 2^n) (p : 0 < x) :
    bits n (x &&& (x-1)) = (bits n x).erase ((bits n x).min' (bit_nonempty h p)) := by
  let m := (bits n x).min' (bit_nonempty h p)
  have b : m ∈ bits n x := min'_mem _ _
  ext i
  rw [bit_inter,mem_inter,mem_erase]
  constructor
  · rintro ⟨a,c⟩
    refine ⟨?_,a⟩
    obtain ⟨j,u,d⟩ := (borrow_bit (i := i) p).mp ((bit_mem.mp c).2.trans (bit_mem.mp a).2.symm)
    exact (lt_of_le_of_lt (min'_le _ j (bit_mem.mpr ⟨bit_range h d,d⟩)) u).ne'
  · rintro ⟨e,a⟩
    have t : m < i := lt_of_le_of_ne (min'_le _ i a) (Ne.symm e)
    exact ⟨a,bit_mem.mpr ⟨(bit_mem.mp a).1,((borrow_bit p).mpr
      ⟨m,t,(bit_mem.mp b).2⟩).trans (bit_mem.mp a).2⟩⟩

end A404254Lean.Mask
