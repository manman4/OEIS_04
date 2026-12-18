import A403799Lean.Filter31
import A403799Lean.Symmetry
import A403799Lean.UpperBounds

/-! The finite search contract. A table on edges serves as a lossless
encoding of a fully reconstructed choice of arm, base and outside colours.
No condition refers to the sequence value. -/
namespace A403799
open Finset

structure Candidate15 (f : Paint) (m : Mark) : Prop where
  marks_ok : Marked f m
  rangeB : 30 ≤ (allCherries f).card ∧ (allCherries f).card ≤ 35
  rangeT : 3 ≤ (full f).card ∧ (full f).card ≤ 7
  classes : ∀ i ∈ full f, (armSet f i).card = 5 ∧ (armSet f i).biUnion support = univ
  disjoint : Set.PairwiseDisjoint (↑(allCherries f) : Set (PairSet 15)) triEdges
  compatible : Set.Pairwise (↑(packed (extras f)) : Set (Finset (Fin 15))) Compatible
  count : (packed (extras f)).card + 5*(full f).card = (allCherries f).card
  arms : ∀ i, Set.PairwiseDisjoint (↑(armSet f i) : Set (PairSet 15)) support
  isolated : ∀ e ∈ outside f, Alone f e
  bases : ∀ v, ∀ p ∈ centered f v, Alone f (base v p) ∧ deg f v (f (base v p)) = 0
  resources : Exact (rest f) (covers f m)
  nonempty_rows : ∀ i ∈ rest f, ∃ x, covers f m i x
  budget : (∑ i, unmarked f m i) + 30 = (allCherries f).card ∧
    (∑ i, excess f m i) + 30 = (allCherries f).card ∧ (∑ i, defect f m i) = 10
  limits : ∀ i ∈ rest f, 1 ≤ defect f m i ∧ defect f m i ≤ (full f).card - 2
  seven : (full f).card = 7 → ∀ i ∈ rest f, 4 ≤ ∑ v, baseCount f v i
  thirty : (full f).card = 3 → (allCherries f).card = 30 → ∀ i, ordinary f m i
  thirtyOne : (full f).card = 3 → (allCherries f).card = 31 →
    (∀ i ∈ rest f, row31 (numCenters f i) (marks m i) (spare f i)
      (unmarked f m i) (excess f m i)) ∧
    8 ≤ ((rest f).filter fun i => unmarked f m i = 0 ∧ excess f m i = 0).card

set_option maxHeartbeats 430000 in
theorem projection15 {f : Paint} (hf : Valid f) : ∃ m, Candidate15 f m := by
  obtain ⟨m,hm⟩ := mark_exists hf
  obtain ⟨l,u,t⟩ := case_bounds f hf
  obtain ⟨n,_,p⟩ := extra_packing f hf
  exact ⟨m,hm,⟨l,u⟩,t,fun _ h => parallel_cover f hf h,triangle_disjoint f (by decide) hf,
    p,n,fun _ _ a _ b ne => arm_partition f (by decide) hf a b ne,
    fun e h => alone_outside (c := f) (e := e) h,fun v p h => ⟨alone_base (v := v) (p := p) (by decide) hf h,
      base_missing f (v := v) (p := p) (by decide) hf h⟩,exact_columns f m hf hm,column_nonempty f m hf hm,
    totals f m hf hm,max_defect f m hf hm,fun h _ hi => seven_bound f hf h hi,
    fun _ hb => filter30 hf hm hb,filter31 hf hm⟩

/-- One row per residual colour. Compact rows need to retain every
preimage during reconstruction, but a solution never needs two copies. -/
theorem distinct_rows {f : Paint} {m : Mark} (h : Candidate15 f m)
    {K : Type} (key : Fin 13 → K)
    (preserve : ∀ i j, key i = key j → ∀ x, covers f m i x → covers f m j x) :
    Set.InjOn key ↑(rest f) :=
  compact_injective h.resources h.nonempty_rows key preserve

/-- The external negative result is split by the two actual search indices.
The Boolean table check is the final check after lifting compact covers. -/
def Negative15 := ∀ t b : ℕ, (3 ≤ t ∧ t ≤ 7) → (30 ≤ b ∧ b ≤ 35) →
  ∀ (f : Paint) (m : Mark), (full f).card = t → (allCherries f).card = b →
    Candidate15 f m → passes f = false

theorem lower15 (checked : Negative15) : ¬ Feasible 15 13 := by
  rintro ⟨f,hf⟩
  obtain ⟨m,h⟩ := projection15 hf
  have bad := checked _ _ h.rangeT h.rangeB f m rfl rfl h
  rw [(passes_iff f).mpr hf] at bad
  contradiction

end A403799
