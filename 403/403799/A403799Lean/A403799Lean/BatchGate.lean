import A403799Lean.FastRows

/-! At t = 3 and B = 30 or 31 the specialised row generator
restricts the exact cover. Lift the same cover through these restrictions. -/
namespace A403799
open Finset
open scoped Classical

lemma strengthen_peels {I X : Type} [DecidableEq I] {hit : I → X → Prop}
    {legal good : I → Prop} {pick : Finset X → X → Prop} {S C}
    (tree : Peels hit legal pick S C) (all : ∀ i ∈ S, good i) :
    Peels hit good pick S C := by
  induction tree with
  | done => exact .done
  | step non mov _ ih =>
    refine .step non ?_ ?_
    · intro x hx px
      obtain ⟨i,hi,_,e,w⟩ := mov x hx px
      exact ⟨i,hi,all i hi,e,w⟩
    · intro x hx px i hi e
      exact ih x hx px i hi e (fun j hj => all j (mem_erase.mp hj).2)

def batchRow (T X : Blocks 15) (k : Stamp) : Prop :=
  ∃ a, Generated T X (unusedEdges T) (T.card - 30) 1 a ∧ compress a = k ∧
    (T.card = 30 → regular5 T a ∧ uCost a = 0 ∧ xCost a = 0) ∧
    (T.card = 31 → batchShape T a ∧
      row31 a.arms.card a.marks.card a.singles.card (uCost a) (xCost a))

/-- The two batch solvers can reject a list if it has fewer than
ten distinct entries or fails to cover all columns. A true compact
cover rules out both tests, even after discarding every numeric cost. -/
def BatchMasks (K : Finset Stamp) (C : Finset Token) : Prop :=
  (K.image Prod.fst).card = 10 ∧
  ∀ M : Finset (Finset Token), K.image Prod.fst ⊆ M →
    (∀ a ∈ M, a ⊆ C) → 10 ≤ M.card ∧ M.biUnion id = C ∧
      Peels (fun a x => x ∈ a) (fun a => a ∈ M) (fun _ _ => True) (K.image Prod.fst) C

theorem mask_projection {f : Paint} {m : Mark} (hf : Valid f) (h : Candidate15 f m)
    (ht : (full f).card = 3) :
    BatchMasks (keysOf (rest f) (raw f m)) (board f) := by
  let bit := fun i => (compress (raw f m i)).1
  have pr := h.masks (Finset Token) bit (fun k x => token x ∈ k)
    (fun i _ => token_correct hf m i)
  have size : ((rest f).image bit).card = 10 := by
    rw [pr.1,rest,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ht]
  unfold BatchMasks keysOf
  rw [image_image]
  refine ⟨size,?_⟩
  intro M sub within
  have bound := card_le_card sub
  refine ⟨le_trans size.ge bound,Subset.antisymm ?_ ?_,peel_cover _ _ _ _ _ sub ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨a,ha,ax⟩ := mem_biUnion.mp hx
    exact within a ha ax
  · intro z hz
    obtain ⟨x,rfl⟩ := token_onto z hz
    obtain ⟨a,⟨ha,hit⟩,_⟩ := pr.2 x
    exact mem_biUnion.mpr ⟨a,sub ha,hit⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨x,hx⟩ := h.nonempty_rows i hi
    exact ⟨token x,(token_correct hf m i x).mpr hx⟩
  · exact fun a ha _ hx => within a (sub ha) hx
  · intro z hz
    obtain ⟨x,rfl⟩ := token_onto z hz
    exact pr.2 x

def FastGate (T X : Blocks 15) (t : ℕ) (K : Finset Stamp) : Prop :=
  t = 3 →
    (T.card = 30 → 10 ≤ (partitions5 T X).card) ∧
    (T.card = 31 → 8 ≤ (partitions5 T X).card) ∧
    BatchMasks K (slots T X (unusedEdges T)) ∧
    Peels usesSlot (batchRow T X) (fun _ _ => True) K (slots T X (unusedEdges T))

theorem fast_projection {f : Paint} {m : Mark} (hf : Valid f) (h : Candidate15 f m) :
    FastGate (allBlocks (classes f) (packed (extras f))) (packed (extras f))
      (classes f).card (keysOf (rest f) (raw f m)) := by
  unfold FastGate
  rw [packed_all,class_count hf,pack_card hf,unused_projection]
  intro ht
  have le := card_le_card (active_subset hf)
  have tree := (compressed_branch hf h).2
  refine ⟨fun hb => le_trans ((h.thresholds ht).1 hb) le,
    fun hb => le_trans ((h.thresholds ht).2 hb) le,mask_projection hf h ht,strengthen_peels tree ?_⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    unfold batchRow
    rw [unused_projection,pack_card hf]
    have gen := generated_rows hf h hi
    rw [ht] at gen
    have c := raw_costs hf h.marks_ok i
    refine ⟨_,gen,rfl,fun hb => ⟨regular_projection hf m (h.ordinaryBlocks ht hb i hi),?_⟩,
      fun hb => ⟨shape_projection hf (h.exceptions ht hb i hi),?_⟩⟩
    · rw [c.1,c.2.1]
      exact h.thirty ht hb i
    · rw [arm_card_raw hf,arms_size,c.1,c.2.1]
      exact (h.thirtyOne ht hb).1 i hi

/-- All orders of consuming these rows respect the three residual budgets.
The defect must also leave at least one unit for each remaining row. -/
inductive Paid : Finset Stamp → ℕ → ℕ → ℕ → Prop
  | done : Paid ∅ 0 0 0
  | step {K : Finset Stamp} {d u x : ℕ} (non : K.Nonempty) (room : K.card ≤ d)
      (guard : ∀ k ∈ K, k.2.1 + (K.card-1) ≤ d ∧ k.2.2.1 ≤ u ∧ k.2.2.2 ≤ x)
      (next : ∀ k ∈ K, Paid (K.erase k) (d-k.2.1) (u-k.2.2.1) (x-k.2.2.2)) :
      Paid K d u x

theorem paid_sums (K : Finset Stamp) (pos : ∀ k ∈ K, 1 ≤ k.2.1) :
    Paid K (∑ k ∈ K, k.2.1) (∑ k ∈ K, k.2.2.1) (∑ k ∈ K, k.2.2.2) := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases eq_empty_or_nonempty K with e|non
    · subst K; simpa using Paid.done
    refine .step non ?_ ?_ ?_
    · simpa using sum_le_sum pos
    · intro k hk
      exact ⟨budget_prune K _ pos k hk,
        single_le_sum (f := fun j : Stamp => j.2.2.1) (fun _ _ => Nat.zero_le _) hk,
        single_le_sum (f := fun j : Stamp => j.2.2.2) (fun _ _ => Nat.zero_le _) hk⟩
    · intro k hk
      have sub (g : Stamp → ℕ) : (∑ j ∈ K, g j) - g k = ∑ j ∈ K.erase k, g j := by
        rw [← add_sum_erase K g hk,Nat.add_sub_cancel_left]
      rw [sub (fun j => j.2.1),sub (fun j => j.2.2.1),sub (fun j => j.2.2.2)]
      exact ih _ (erase_ssubset hk) (fun j hj => pos j (mem_erase.mp hj).2)

end A403799
