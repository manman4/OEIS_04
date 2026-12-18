import A403799Lean.OrdinaryBlocks
import A403799Lean.Relabel
import A403799Lean.Exceptional
import A403799Lean.ClassPairs
import A403799Lean.Seventh
import A403799Lean.UpperBounds

/-! The finite search contract. A table on edges serves as a lossless
encoding of a fully reconstructed choice of arm, base and outside colours.
No condition refers to the sequence value. -/
namespace A403799
open Finset

structure Candidate15 (f : Paint) (m : Mark) : Prop where
  marks_ok : Marked f m
  types : PairTypes f
  finalClass : (full f).card = 7 → ∀ i ∈ full f,
    residual f i = packed (armSet f i) ∧ (residual f i).card = 5
  partition : ∀ i, Exact (parts f i) (fun p v => v ∈ region f i p)
  bounds : ∀ i ∈ rest f, ∀ v ∈ holes f i,
    let j := baseCount f v i
    let r := (allCherries f).card - 30
    let D := (full f).card - 2
    (m v = i → 2 ≤ j ∧ j ≤ 2+r ∧ j-1 ≤ 3*D) ∧
    (m v ≠ i → 1 ≤ r ∧ j ≤ r ∧ j+2 ≤ 3*D)
  ordinaryBlocks : (full f).card = 3 → (allCherries f).card = 30 →
    ∀ i ∈ rest f, ∃ S, ThreeBlocks f i S
  exceptions : (full f).card = 3 → (allCherries f).card = 31 →
    ∀ i ∈ rest f, Geometry31 f m i
  keys : Set.InjOn (rowKey f m) ↑(rest f)
  masks : ∀ (K : Type) [DecidableEq K] (key : Fin 13 → K) (bits : K → Column f → Prop),
    (∀ i ∈ rest f, ∀ x, bits (key i) x ↔ covers f m i x) →
    ((rest f).image key).card = (rest f).card ∧ Exact ((rest f).image key) bits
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
  thresholds : (full f).card = 3 →
    ((allCherries f).card = 30 → 10 ≤ (active f).card) ∧
    ((allCherries f).card = 31 → 8 ≤ (active f).card)
  thirty : (full f).card = 3 → (allCherries f).card = 30 → ∀ i, ordinary f m i
  thirtyOne : (full f).card = 3 → (allCherries f).card = 31 →
    (∀ i ∈ rest f, row31 (numCenters f i) (marks m i) (spare f i)
      (unmarked f m i) (excess f m i)) ∧
    8 ≤ ((rest f).filter fun i => unmarked f m i = 0 ∧ excess f m i = 0).card

lemma isolated_projection {n k} (f : Coloring n k) : ∀ e ∈ outside f, Alone f e :=
  fun e h => alone_outside (c := f) (e := e) h

lemma bases_projection {n k} (f : Coloring n k) (hn : 4 ≤ n) (hf : Valid f) :
    ∀ v, ∀ p ∈ centered f v, Alone f (base v p) ∧ deg f v (f (base v p)) = 0 :=
  fun v p h => ⟨alone_base (c := f) (v := v) (p := p) hn hf h,
    base_missing f (v := v) (p := p) hn hf h⟩

lemma arms_projection {n k} (f : Coloring n k) (hn : 4 ≤ n) (hf : Valid f) :
    ∀ i, Set.PairwiseDisjoint (↑(armSet f i) : Set (PairSet n)) support :=
  fun _ _ a _ b ne => arm_partition f hn hf a b ne

set_option maxHeartbeats 950000 in
theorem projection15 {f : Paint} (hf : Valid f) : ∃ m, Candidate15 f m := by
  obtain ⟨m,hm⟩ := mark_exists hf
  have h := case_bounds f hf
  have x := extra_packing f hf
  exact ⟨m, {
    marks_ok := hm, types := pair_types hf, finalClass := seventh hf,
    partition := row_partition hf,
    bounds := fun _ hi _ hv => star_limits hf hm hi _ hv,
    ordinaryBlocks := fun t b i hi => three_blocks hf hm t hi (filter30 hf hm b i),
    exceptions := geometry31 hf hm,
    keys := compact_injective (exact_columns f m hf hm) (column_nonempty f m hf hm)
      (rowKey f m) (fun _ _ e x => ((key_exact e).1 x).mp),
    masks := fun _ _ key bits => project_masks (exact_columns f m hf hm)
      (column_nonempty f m hf hm) key bits,
    rangeB := ⟨h.1,h.2.1⟩, rangeT := h.2.2,
    classes := fun _ hi => parallel_cover f hf hi, disjoint := triangle_disjoint f (by decide) hf,
    compatible := x.2.2, count := x.1, arms := arms_projection f (by decide) hf,
    isolated := isolated_projection f, bases := bases_projection f (by decide) hf,
    resources := exact_columns f m hf hm, nonempty_rows := column_nonempty f m hf hm,
    budget := totals f m hf hm, limits := max_defect f m hf hm,
    seven := fun t _ hi => seven_bound f hf t hi,
    thresholds := fast_threshold hf hm,
    thirty := fun _ b => filter30 hf hm b, thirtyOne := filter31 hf hm }⟩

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
