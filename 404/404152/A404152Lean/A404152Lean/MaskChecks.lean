import A404152Lean.MaskUpper
import A404152Lean.Envelope
import A404152Lean.Direct

/-! Connect nonempty masks to the sum table and the three upper tests. -/
namespace A404152Lean.Mask
open Finset

variable {v : ℕ → ℤ} {k m : ℕ}

def inputs (v : ℕ → ℤ) (k : ℕ) : List (Finset ℤ) :=
  (descend (2^k-1) (2^k-1)).map (fun m => (bits m).image v)

theorem mem_inputs {U : Finset ℤ} :
    U ∈ inputs v k ↔ U ⊆ (range k).image v ∧ U.Nonempty := by
  constructor
  · intro i
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp i
    rw [all_submasks,bits_full] at h
    exact ⟨image_subset_image h.2,image_nonempty.mpr (positive.mp h.1)⟩
  · rintro ⟨s,n⟩
    obtain ⟨a,h,rfl⟩ := subset_image_iff.mp s
    obtain ⟨m,rfl⟩ := exists_mask a
    exact List.mem_map.mpr ⟨m,all_submasks.mpr
      ⟨positive.mpr (image_nonempty.mp n),by rwa [bits_full]⟩,rfl⟩

theorem scan_masks (v : ℕ → ℤ) (k : ℕ) :
    Scan (fun _ => 0) (inputs v k) ↔ Good ((range k).image v) := by
  rw [scan_iff _ _ (fun _ i => (mem_inputs.mp i).2)]
  constructor
  · intro t U V s r p q
    exact t.2 U (mem_inputs.mpr ⟨s,p⟩) V (mem_inputs.mpr ⟨r,q⟩)
  · intro g
    refine ⟨fun _ _ => Or.inl rfl,?_⟩
    intro U i V j
    obtain ⟨s,p⟩ := mem_inputs.mp i
    obtain ⟨r,q⟩ := mem_inputs.mp j
    exact g s r p q

theorem high_input (j : Set.InjOn v (range k)) {i b : ℕ} (h : i < k) (q : b < 2^i) :
    let U := (bits (2^i+b)).image v
    U ∈ inputs v k ∧ U.sum id = total v b + v i ∧ U.card = (bits b).card+1 := by
  have l : 2^i+b < 2^k := by
    have t : 2^(i+1) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at t
    omega
  have s := bits_range.mpr l
  have a := j.mono (coe_subset.mpr s)
  have t := high_step v q
  exact ⟨mem_inputs.mpr ⟨image_subset_image s,image_nonempty.mpr
    (by rw [insert_high q]; exact insert_nonempty _ _)⟩,
    (total_image a).symm.trans t.1,(card_image_of_injOn a).trans t.2⟩

/-- The two nested subset loops use s xor a for the unused positions. -/
theorem row_sides {s a b : ℕ} :
    (a ∈ descend s s ∧ b ∈ descend (s ^^^ a) (s ^^^ a)) ↔
      (bits a).Nonempty ∧ bits a ⊆ bits s ∧ (bits b).Nonempty ∧ bits b ⊆ bits s \ bits a := by
  rw [all_submasks,all_submasks,positive,positive]
  constructor
  · rintro ⟨⟨p,h⟩,q,u⟩
    rw [bits_xor h] at u
    exact ⟨p,h,q,u⟩
  · rintro ⟨p,h,q,u⟩
    exact ⟨⟨p,h⟩,q,by rwa [bits_xor h]⟩

structure Checks : Prop where
  at19 : WitnessTest p19 5
  at29 : WitnessTest p29 6
  at43 : WitnessTest p43 7

theorem checks_iff : Checks ↔ UpperChecks := by
  have a := witness_iff (P := p19) (k := 5) (by simp [Positive,p19]) (by decide)
  have b := witness_iff (P := p29) (k := 6) (by simp [Positive,p29]) (by decide)
  have c := witness_iff (P := p43) (k := 7) (by simp [Positive,p43]) (by decide)
  exact ⟨fun h => ⟨a.mp h.at19,b.mp h.at29,c.mp h.at43⟩,
    fun h => ⟨a.mpr h.at19,b.mpr h.at29,c.mpr h.at43⟩⟩

theorem output_of_masks {N : Cone.Policy} (s : Cone.SingleChecks) (t : Cone.SplitChecks N)
    (u : Checks) {i : ℕ} (a : 1 ≤ i) (b : i ≤ 43) : h i = value i :=
  Envelope.output_correct s t (checks_iff.mp u) a b

end A404152Lean.Mask
