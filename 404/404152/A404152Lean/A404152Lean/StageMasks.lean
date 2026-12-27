import A404152Lean.MaskSums
import A404152Lean.Stages

/-! Bit positions in every prefix of the two-group search. -/
namespace A404152Lean.Mask
open Finset Cone

def parityMask (n t : ℕ) (o : Bool) : ℕ :=
  if o then 2^n-1 else (2^(n+t)-1) ^^^ (2^n-1)

theorem parity_bits (n t : ℕ) (o : Bool) :
    bits (parityMask n t o) = if o then range n else range (n+t) \ range n := by
  cases o with
  | true => exact bits_full _
  | false =>
    have s : bits (2^n-1) ⊆ bits (2^(n+t)-1) := by
      rw [bits_full,bits_full]
      exact range_mono (Nat.le_add_right n t)
    simp only [parityMask,Bool.false_eq_true,if_false,bits_xor s,bits_full]

structure Numbered (D : Stage) (n t : ℕ) (o : Bool) (p : D.I → ℕ) : Prop where
  inj : Function.Injective p
  full : univ.image p = range (n+t)
  parity : ∀ i, D.odd i ↔ p i ∈ bits (parityMask n t o)

variable {D : Stage} {n t : ℕ} {o : Bool} {p : D.I → ℕ}

theorem Numbered.bound (h : Numbered D n t o p) (i : D.I) : p i < n+t := by
  apply mem_range.mp
  rw [← h.full]
  exact mem_image_of_mem _ (mem_univ _)

theorem start_numbered (N : Policy) (n : ℕ) (o : Bool) :
    Numbered (start N n o) n 0 o (fun i : Fin n => i.val) := by
  refine ⟨Fin.val_injective,?_,?_⟩
  · change univ.image (fun i : Fin n => i.val) = range n
    ext j
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨i,rfl⟩; exact i.isLt,fun h => ⟨⟨j,h⟩,rfl⟩⟩
  · intro i
    change o = true ↔ (i : Fin n).val ∈ bits (parityMask n 0 o)
    cases o <;> simp [parity_bits]

theorem Numbered.more_positions (h : Numbered D n t o p) (N : Policy) :
    Numbered (more N o D) n (t+1) o (prepend (n+t) p) := by
  have lt := h.bound
  refine ⟨?_,?_,?_⟩
  · change Function.Injective (prepend (n+t) p)
    rintro (_ | i) (_ | j) e
    · rfl
    · exact ((lt j).ne e.symm).elim
    · exact ((lt i).ne e).elim
    · exact congrArg some (h.inj e)
  · change univ.image (prepend (n+t) p) = range (n+t+1)
    rw [range_add_one,← h.full]
    ext j
    simp [Option.exists,prepend,eq_comm]
  · change ∀ i : Option D.I, prepend (o = false) D.odd i ↔
      prepend (n+t) p i ∈ bits (parityMask n (t+1) o)
    rintro (_ | i)
    · cases o <;> simp [prepend,parity_bits]
    · simp only [prepend,h.parity,parity_bits]
      have := lt i
      cases o <;> simp; omega

theorem prefix_numbered (N : Policy) (n t : ℕ) (o : Bool) :
    ∃ p, Numbered (series N n o t) n t o p := by
  induction t with
  | zero => exact ⟨_,start_numbered N n o⟩
  | succ t ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨_,h.more_positions N⟩

theorem series_numbered (N : Policy) (n t : ℕ) (o : Bool) :
    Numbered (series N n o t) n t o (series N n o t).pos := by
  induction t with
  | zero => exact start_numbered N n o
  | succ t ih =>
    have e : Fintype.card (series N n o t).I = n+t := by
      have z := congrArg Finset.card ih.full
      rw [card_image_of_injective _ ih.inj,card_univ,card_range] at z
      exact z
    have r := ih.more_positions N
    change Numbered (more N o (series N n o t)) n (t+1) o
      (prepend (Fintype.card (series N n o t).I) (series N n o t).pos)
    rwa [e]

theorem Numbered.count (h : Numbered D n t o p) (s : Finset D.I) {m : ℕ}
    (e : bits m = s.image p) :
    (bits m).card = s.card ∧
      (bits (m &&& parityMask n t o)).card = (s ∩ maskOf D.odd).card := by
  have z : bits m ∩ bits (parityMask n t o) = (s ∩ maskOf D.odd).image p := by
    rw [e]
    ext j
    simp only [mem_inter,mem_image,maskOf,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,odd⟩
      exact ⟨i,⟨hi,(h.parity i).mpr odd⟩,rfl⟩
    · rintro ⟨i,⟨hi,odd⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,(h.parity i).mp odd⟩
  rw [bits_and,z,e,card_image_of_injective _ h.inj,card_image_of_injective _ h.inj]
  trivial

theorem Numbered.added_iff (h : Numbered D n t o p) (N : Policy)
    (s : Finset (Option D.I)) {m : ℕ} (e : bits m = s.image (prepend (n+t) p)) :
    s ∈ added D.I o (maskOf (prepend (o = false) D.odd)) ↔
      (bits m).card = 6 ∧ n+t ∈ bits m ∧
        (o = true ∨ (bits (m &&& parityMask n (t+1) o)).card ≠ 1) := by
  have num := h.more_positions N
  have new : n+t ∈ bits m ↔ none ∈ s := by
    rw [e]
    constructor
    · intro q
      obtain ⟨i,hi,eq⟩ := mem_image.mp q
      have u : i = none := num.inj eq
      rwa [← u]
    · exact fun j => mem_image_of_mem (prepend (n+t) p) j
  obtain ⟨a,b⟩ := num.count s e
  rw [a,b,new]
  simp [added,more]

end A404152Lean.Mask
