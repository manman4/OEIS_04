import A404152Lean.Definitions

/-! Natural-number masks. Bit i is position i of a zero-based array
and position i+1 of a cone. The descending loop stops before zero. -/
namespace A404152Lean.Mask
open Finset

def bits (m : ℕ) : Finset ℕ := (range m).filter (fun i => m.testBit i)

variable {a b i k m : ℕ}

@[simp] theorem mem_bits : i ∈ bits m ↔ m.testBit i = true := by
  simp only [bits,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h))

theorem bits_injective : Function.Injective bits := by
  intro a b e
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (by rw [← mem_bits,← mem_bits,e])

@[simp] theorem bits_zero : bits 0 = ∅ := by simp [bits]

theorem bits_full (k : ℕ) : bits (2^k-1) = range k := by
  ext i; simp

theorem bits_one (i : ℕ) : bits (2^i) = {i} := by
  ext j; simp [Nat.testBit_two_pow,eq_comm]

theorem cone_position (i : ℕ) (hi : 1 ≤ i) : bits (1 <<< (i-1)) = {i-1} ∧
    ∀ j : ℕ, 1 ≤ j → (j-1 ∈ bits (1 <<< (i-1)) ↔ j = i) := by
  rw [Nat.shiftLeft_eq,one_mul,bits_one]
  simp only [mem_singleton]
  exact ⟨trivial,fun j hj => by omega⟩

theorem bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext; simp

theorem bits_or (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by
  ext; simp

theorem bits_xor (h : bits b ⊆ bits a) : bits (a ^^^ b) = bits a \ bits b := by
  ext i
  have t : a.testBit i = true ∨ b.testBit i = false := by
    by_cases e : b.testBit i = true
    · exact .inl (mem_bits.mp (h (mem_bits.mpr e)))
    · exact .inr (by simpa using e)
  simp only [mem_bits,mem_sdiff,Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem bits_subset : bits a ⊆ bits b ↔ a &&& b = a := by
  rw [← bits_injective.eq_iff (a := a &&& b),bits_and,inter_eq_left]

theorem sub_le (h : bits a ⊆ bits b) : a ≤ b :=
  (bits_subset.mp h) ▸ (Nat.and_le_right (n := a) (m := b))

theorem bits_range : bits m ⊆ range k ↔ m < 2^k := by
  rw [← bits_full]
  refine ⟨fun h => ?_,fun h => bits_subset.mpr (Nat.and_two_pow_sub_one_of_lt_two_pow h)⟩
  have := sub_le h
  have : 0 < 2^k := Nat.two_pow_pos _
  omega

theorem exists_mask (S : Finset ℕ) : ∃ m, bits m = S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,bits_zero⟩
  | insert i S _ ih =>
    obtain ⟨m,rfl⟩ := ih
    exact ⟨2^i ||| m,by rw [bits_or,bits_one,singleton_union]⟩

theorem all_masks (S : Finset ℕ) :
    S ⊆ range k ↔ ∃! m, m < 2^k ∧ bits m = S := by
  obtain ⟨m,rfl⟩ := exists_mask S
  exact ⟨fun s => ⟨m,⟨bits_range.mp s,rfl⟩,fun _ j => bits_injective j.2⟩,
    fun h => by obtain ⟨a,h,_⟩ := h; rw [← h.2]; exact bits_range.mpr h.1⟩

def prev (m a : ℕ) : ℕ := (a-1) &&& m

theorem prev_lt (m : ℕ) (p : 0 < a) : prev m a < a :=
  Nat.and_le_left.trans_lt (by omega)

theorem prev_subset (m a : ℕ) : bits (prev m a) ⊆ bits m := by
  rw [prev,bits_and]; exact inter_subset_right

private theorem halved (h : bits a ⊆ bits m) : bits (a/2) ⊆ bits (m/2) := by
  rw [bits_subset,← Nat.and_div_two,bits_subset.mp h]

/-- For even a, halving preserves the strict comparison b < a.
For odd a, subtracting one only clears the least significant bit. -/
theorem prev_max (s : bits a ⊆ bits m) (t : bits b ⊆ bits m) (h : b < a) :
    b ≤ prev m a := by
  induction a using Nat.strong_induction_on generalizing b m with
  | h a ih =>
    by_cases odd : a % 2 = 1
    · have sub : bits (a-1) ⊆ bits a := by
        intro i j
        rw [mem_bits] at j ⊢
        cases i with
        | zero => simp [odd]
        | succ i =>
          rw [Nat.testBit_succ,show (a-1)/2 = a/2 by omega] at j
          exact (Nat.testBit_succ a i).trans j
      rw [prev,bits_subset.mp (sub.trans s)]
      omega
    · have e : (prev m a)/2 = prev (m/2) (a/2) := by
        rw [prev,prev,Nat.and_div_two,show (a-1)/2 = a/2-1 by omega]
      have l := ih (a/2) (by omega) (halved s) (halved t) (by omega)
      rw [← e] at l
      by_cases o : b % 2 = 1
      · have mb := (Nat.and_mod_two_eq_one.mp (show (b &&& m)%2 = 1 by
          rw [bits_subset.mp t,o])).2
        have v : (prev m a)%2 = 1 := Nat.and_mod_two_eq_one.mpr ⟨by omega,mb⟩
        omega
      · omega

def descend (m : ℕ) (a : ℕ) : List ℕ :=
  if _p : 0 < a then a :: descend m (prev m a) else []
termination_by a
decreasing_by exact prev_lt m _p

theorem mem_descend (s : bits a ⊆ bits m) :
    b ∈ descend m a ↔ 0 < b ∧ b ≤ a ∧ bits b ⊆ bits m := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [descend]
    split
    · rename_i p
      have lt := prev_lt m p
      rw [List.mem_cons,ih _ lt (prev_subset m a)]
      constructor
      · rintro (rfl | ⟨o,l,u⟩)
        · exact ⟨p,le_rfl,s⟩
        · exact ⟨o,l.trans lt.le,u⟩
      · rintro ⟨o,l,u⟩
        exact l.eq_or_lt.imp_right fun h => ⟨o,prev_max s u h,u⟩
    · simp; omega

theorem descend_nodup (s : bits a ⊆ bits m) : (descend m a).Nodup := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [descend]
    split
    · rename_i p
      have lt := prev_lt m p
      rw [List.nodup_cons,mem_descend (prev_subset m a)]
      exact ⟨fun h => lt.not_ge h.2.1,ih _ lt (prev_subset m a)⟩
    · exact .nil

theorem all_submasks : b ∈ descend m m ↔ 0 < b ∧ bits b ⊆ bits m := by
  rw [mem_descend (Subset.refl _)]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub_le h.2,h.2⟩⟩

theorem proper_submasks : b ∈ descend m (prev m m) ↔ 0 < b ∧ bits b ⊂ bits m := by
  rw [mem_descend (prev_subset m m)]
  constructor
  · rintro ⟨p,l,s⟩
    have pos := p.trans_le (sub_le s)
    exact ⟨p,s,fun t => (prev_lt m pos).not_ge ((sub_le t).trans l)⟩
  · rintro ⟨p,s,u⟩
    have lt := (sub_le s).lt_of_ne (fun e => u (by rw [e]))
    exact ⟨p,prev_max (Subset.refl _) s lt,s⟩

end A404152Lean.Mask
