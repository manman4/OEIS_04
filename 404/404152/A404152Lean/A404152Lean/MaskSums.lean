import A404152Lean.Masks

/-! The two subset-sum recurrences remove opposite ends of the support.
The direct table adjoins the greatest index. Odd-support pruning clears
the least significant set bit. -/
namespace A404152Lean.Mask
open Finset

variable {i j k m : ℕ}

theorem positive : 0 < m ↔ (bits m).Nonempty := by
  rw [Nat.pos_iff_ne_zero,nonempty_iff_ne_empty,← bits_zero,bits_injective.ne_iff]

theorem insert_high (h : j < 2^i) : bits (2^i+j) = insert i (bits j) := by
  ext t
  rw [mem_bits,mem_insert,mem_bits,← Nat.mul_one (2^i),Nat.testBit_two_pow_mul_add 1 h]
  by_cases e : t < i
  · simp [e,e.ne]
  · have z := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt e)))
    simp [e,z,Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega

theorem high_unique (p : 0 < m) (h : m < 2^k) :
    ∃! t : ℕ × ℕ, t.1 < k ∧ t.2 < 2^t.1 ∧ m = 2^t.1 + t.2 := by
  have ne := positive.mp p
  let i := (bits m).max' ne
  have hi := mem_range.mp (bits_range.mpr h (max'_mem _ ne))
  have lo : 2^i ≤ m := Nat.ge_two_pow_of_testBit (mem_bits.mp (max'_mem _ ne))
  have up : m < 2^(i+1) := bits_range.mp fun t ht =>
    mem_range.mpr (Nat.lt_succ_of_le (le_max' _ t ht))
  rw [pow_succ] at up
  refine ⟨(i,m-2^i),⟨hi,by change m-2^i < 2^i; omega,Nat.add_sub_of_le lo |>.symm⟩,?_⟩
  rintro ⟨a,b⟩ ⟨_,hb,eq⟩
  change b < 2^a at hb
  change m = 2^a+b at eq
  have e : a = i := by
    rcases lt_trichotomy a i with t | t | t
    · have q : 2^(a+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) t
      rw [pow_succ] at q
      omega
    · exact t
    · have q : 2^(i+1) ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) t
      rw [pow_succ] at q
      omega
  subst a
  exact Prod.ext rfl (show b = m-2^i by omega)

def total (v : ℕ → ℤ) (m : ℕ) : ℤ := (bits m).sum v

theorem total_zero (v : ℕ → ℤ) : total v 0 = 0 := by simp [total]

theorem high_step (v : ℕ → ℤ) (h : j < 2^i) :
    total v (2^i+j) = total v j + v i ∧ (bits (2^i+j)).card = (bits j).card+1 := by
  have z : i ∉ bits j := by simp [Nat.testBit_lt_two_pow h]
  simp only [total,insert_high h,sum_insert z,card_insert_of_notMem z]
  exact ⟨add_comm _ _, trivial⟩

theorem clear_low (hi : i ∈ bits m) (low : ∀ t ∈ bits m, i ≤ t) :
    bits (m &&& (m-1)) = (bits m).erase i := by
  induction i generalizing m with
  | zero =>
    have o : m % 2 = 1 := by simpa using hi
    ext t
    cases t with
    | zero =>
      have z : (m-1)%2 = 0 := by omega
      simp [z]
    | succ t => simp [Nat.testBit_succ,Nat.and_div_two,show (m-1)/2 = m/2 by omega]
  | succ i ih =>
    have z : 0 ∉ bits m := fun j => Nat.not_succ_le_zero _ (low 0 j)
    have even : m % 2 ≠ 1 := by simpa using z
    have p := positive.mpr ⟨_,hi⟩
    have h : i ∈ bits (m/2) := by simpa [Nat.testBit_succ] using hi
    have e := ih h (fun t j => Nat.le_of_succ_le_succ (low (t+1)
      (by simpa [Nat.testBit_succ] using j)))
    ext t
    cases t with
    | zero => simp [even]
    | succ t =>
      have u := Finset.ext_iff.mp e t
      simpa [Nat.testBit_succ,Nat.and_div_two,show (m-1)/2 = m/2-1 by omega] using u

theorem low_step (v : ℕ → ℤ) (p : 0 < m) :
    total v m = total v (m &&& (m-1)) + v ((bits m).min' (positive.mp p)) := by
  have ne := positive.mp p
  have e := clear_low (min'_mem _ ne) (fun t h => min'_le _ t h)
  unfold total
  rw [e,sum_erase_add _ _ (min'_mem _ ne)]

theorem even_signs {S : Finset ℕ} (sub : S ⊆ range k) :
    0 ∉ S ↔ ∃ m, m < 2^k ∧ m % 2 = 0 ∧ bits m = S := by
  obtain ⟨m,⟨a,rfl⟩,_⟩ := (all_masks S).mp sub
  constructor
  · intro n
    simp at n
    exact ⟨m,a,by omega,rfl⟩
  · rintro ⟨b,_,h,e⟩
    rw [← e]
    simp [h]

end A404152Lean.Mask
