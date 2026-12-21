import A401266Lean.SwapBounds

/-! The exchange blocks inject into the other blocks meeting T. The
lower and upper counts coincide, so both row bounds are sharp. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

noncomputable def outputs (S : Points) (D B : Family) (T : Points) :=
  (extensions S D T).biUnion fun d => (moves S D T d).image (result S D B T d)

def others (B : Family) (T : Points) (t : ℕ) := (B.erase T).filter (fun U => t ∈ U)

theorem mem_others : U ∈ others B T u ↔ U ≠ T ∧ U ∈ B ∧ u ∈ U := by
  simp [others,and_assoc]

variable (h : CubicModel S D B)
include h

theorem output_count (ht : T ∈ B) :
    (outputs S D B T).card = ∑ d ∈ extensions S D T, (moves S D T d).card := by
  have dis : (extensions S D T : Set ℕ).PairwiseDisjoint
      (fun d => (moves S D T d).image (result S D B T d)) := by
    intro d hd e he hn
    refine disjoint_left.mpr ?_
    intro U hu hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,eq⟩ := mem_image.mp hv
    exact hn (h.recover_result ht hd hw he hv eq.symm).1
  rw [outputs,card_biUnion dis]
  apply sum_congr rfl
  intro d hd
  exact card_image_of_injOn fun _ hw _ hv eq => (h.recover_result ht hd hw hd hv eq).2

theorem output_sub (ht : T ∈ B) : outputs S D B T ⊆ T.biUnion (others B T) := by
  intro U hu
  obtain ⟨d,hd,hU⟩ := mem_biUnion.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hU
  have p := h.result_spec ht hd hw
  obtain ⟨t,htt,he⟩ := p.form
  refine mem_biUnion.mpr ⟨t,htt,mem_others.mpr
    ⟨?_,(mem_active.mp p.activeBlock).1,by rw [he]; simp⟩⟩
  intro eq
  exact p.left (eq ▸ (show d ∈ result S D B T d w by rw [he]; simp))

theorem other_count (ht : T ∈ B) (hu : u ∈ T) :
    (others B T u).card + 1 = degree B u ∧ (others B T u).card ≤ 2 := by
  have eq : others B T u = (B.filter fun U => u ∈ U).erase T := by ext; simp [others,and_assoc]
  have mem : T ∈ B.filter (fun U => u ∈ U) := mem_filter.mpr ⟨ht,hu⟩
  have pos := card_pos.mpr (show (B.filter (fun U => u ∈ U)).Nonempty from ⟨_,mem⟩)
  have hd := h.counts _ (h.sys.inside _ ht hu)
  rw [eq,card_erase_of_mem mem]
  unfold degree at *
  omega

theorem totals (ht : T ∈ active S D B) :
    outputs S D B T = T.biUnion (others B T) ∧
    (outputs S D B T).card = 6 ∧
    (∀ d ∈ extensions S D T, (moves S D T d).card + (extensions S D T).card = 5) ∧
    ∀ u ∈ T, degree B u = 3 := by
  have cases' := h.extension_cases ht
  have hb := (mem_active.mp ht).1
  let k := 5 - (extensions S D T).card
  have six : (∑ _ ∈ extensions S D T, k) = 6 := by
    rw [sum_const]
    unfold k
    rcases cases' with hc|hc <;> rw [hc] <;> decide
  have lower : ∀ d ∈ extensions S D T, k ≤ (moves S D T d).card :=
    fun _ hd => Nat.sub_le_iff_le_add.mpr (by have := (h.move_counts hb hd).1; omega)
  have lo := sum_le_sum lower
  rw [six,← h.output_count hb] at lo
  have upper : ∀ u ∈ T, (others B T u).card ≤ 2 := fun _ hu => (h.other_count hb hu).2
  have six' : (∑ _ ∈ T, (2 : ℕ)) = 6 := by rw [sum_const,h.sys.triple _ hb]; decide
  have hi := sum_le_sum upper
  rw [six'] at hi
  have sub := h.output_sub hb
  have mid := card_le_card sub
  have mid' : (T.biUnion (others B T)).card ≤ ∑ u ∈ T, (others B T u).card := card_biUnion_le
  refine ⟨eq_of_subset_of_card_le sub (by omega),by omega,?_,?_⟩
  · intro d hd
    have le := lower _ hd
    by_contra hn
    have lt : k < (moves S D T d).card := by unfold k at *; omega
    have hv := sum_lt_sum lower ⟨d,hd,lt⟩
    rw [six,← h.output_count hb] at hv
    omega
  · intro u hu
    have := h.other_count hb hu
    by_contra hn
    have hv := sum_lt_sum upper ⟨u,hu,by omega⟩
    rw [six'] at hv
    omega

end A401266Lean.CubicModel
