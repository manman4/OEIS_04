import A404254Lean.ClearBit

/-! Population count and isolation of the lowest bit within a finite word. -/
namespace A404254Lean.Mask
open Finset
variable {n x : ℕ}

theorem first_set (h : x < 2^n) (p : 0 < x) :
    let i := (bits n x).min' (bit_nonempty h p)
    i < n ∧ x.testBit i = true ∧ ∀ j < i, x.testBit j = false := by
  intro i
  have a := bit_mem.mp (min'_mem _ (bit_nonempty h p))
  refine ⟨a.1,a.2,?_⟩
  intro j b
  cases e : x.testBit j with
  | false => rfl
  | true => exact False.elim (b.not_ge (min'_le _ j (bit_mem.mpr ⟨bit_range h e,e⟩)))

theorem lowest_mask (h : x < 2^n) (p : 0 < x) :
    x &&& (2^n-x) = 2 ^ ((bits n x).min' (bit_nonempty h p)) := by
  let m := (bits n x).min' (bit_nonempty h p)
  have a : m ∈ bits n x := min'_mem _ _
  have z : x-1 < 2^n := by omega
  apply bit_inj (Nat.and_le_left.trans_lt h)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (bit_mem.mp a).1)
  rw [bit_single (bit_mem.mp a).1,bit_inter,show 2^n-x = 2^n-(x-1+1) by omega,bit_compl z]
  have b := clear_min h p
  rw [bit_inter] at b
  ext j
  have c := Finset.ext_iff.mp b j
  rw [mem_inter,mem_erase] at c
  simp only [mem_inter,mem_sdiff,mem_singleton]
  by_cases t : j = m
  · subst j
    exact iff_of_true ⟨a,mem_range.mpr (bit_mem.mp a).1,fun u => (c.mp ⟨a,u⟩).1 rfl⟩ rfl
  · exact iff_of_false (fun u => u.2.2 (c.mpr ⟨t,u.1⟩).2) t

theorem pop_count (count : ℕ → ℕ) (zero : count 0 = 0)
    (step : ∀ z, 0 < z → count z = count (z &&& (z-1)) + 1)
    (h : x < 2^n) : count x = (bits n x).card := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x = 0
    · subst x
      have b : bits n 0 = ∅ := by ext; simp [bit_mem]
      simp [b,zero]
    have p : 0 < x := by omega
    have u : x &&& (x-1) < x := Nat.and_le_right.trans_lt (by omega)
    rw [step x p,ih _ u (u.trans h),clear_min h p,card_erase_of_mem (min'_mem _ _)]
    have := card_pos.mpr (bit_nonempty h p)
    omega

end A404254Lean.Mask
