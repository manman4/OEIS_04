import A404254Lean.Visits

/-! Mathematical semantics of masks with a fixed number of low bits. -/
namespace A404254Lean.Mask
open Finset
variable {n x i : ℕ}

def bits (n x : ℕ) : Vertices := (range n).filter (fun j => x.testBit j)

theorem bit_mem : i ∈ bits n x ↔ i < n ∧ x.testBit i = true := by
  simp [bits]

theorem bit_range (h : x < 2^n) (e : x.testBit i = true) : i < n := by
  by_contra! a
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) a))] at e
  contradiction

theorem bit_inj {y : ℕ} (a : x < 2^n) (b : y < 2^n) (h : bits n x = bits n y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro p
    exact (bit_mem.mp (h ▸ (bit_mem.mpr ⟨bit_range a p,p⟩ : j ∈ bits n x) : j ∈ bits n y)).2
  · intro p
    exact (bit_mem.mp (h.symm ▸ (bit_mem.mpr ⟨bit_range b p,p⟩ : j ∈ bits n y) : j ∈ bits n x)).2

theorem bit_full (n : ℕ) : bits n (2^n-1) = range n := by
  ext; simp [bit_mem,Nat.testBit_two_pow_sub_one]

theorem bit_single (a : i < n) : bits n (2^i) = {i} := by
  ext j
  simp [bit_mem,Nat.testBit_two_pow,eq_comm (a := i)]
  omega

theorem bit_inter (n x y : ℕ) : bits n (x &&& y) = bits n x ∩ bits n y := by
  ext; simp [bit_mem,Nat.testBit_and]; tauto

theorem bit_union (n x y : ℕ) : bits n (x ||| y) = bits n x ∪ bits n y := by
  ext; simp [bit_mem,Nat.testBit_or]; tauto

theorem bit_compl (h : x < 2^n) : bits n (2^n-(x+1)) = range n \ bits n x := by
  ext i
  by_cases a : i < n <;> simp [bit_mem,Nat.testBit_two_pow_sub_succ h,a]

theorem bit_drop (a : i ∈ bits n x) : bits n (x ^^^ (2^i)) = (bits n x).erase i := by
  ext j
  by_cases b : i = j
  · subst j
    simp [bit_mem,Nat.testBit_xor,(bit_mem.mp a).2]
  · simp [bit_mem,Nat.testBit_xor,b,Ne.symm b]

theorem bit_realize {s : Vertices} (a : s ⊆ range n) :
    ∃ x < 2^n, bits n x = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Nat.pow_pos (by decide),by ext; simp [bit_mem]⟩
  | @insert j s _ ih =>
    obtain ⟨b,c⟩ := insert_subset_iff.mp a
    obtain ⟨x,h,e⟩ := ih c
    refine ⟨2^j ||| x,?_,by rw [bit_union,bit_single (mem_range.mp b),e]; simp⟩
    by_contra! u
    obtain ⟨k,d,f⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow u
    have ne : j ≠ k := ((mem_range.mp b).trans_le d).ne
    simp [Nat.testBit_or,ne] at f
    exact (bit_range h f).not_ge d

end A404254Lean.Mask
