import A404152Lean.Bounds
import A404152Lean.Masks

/-! The numerical mask determines the order of each loop. Among equal
lengths the stable row sort retains descending left and right masks. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} [DecidableEq ι]

noncomputable def codeOf (pos : ι → ℕ) (s : Finset ι) : ℕ :=
  Classical.choose (Mask.exists_mask (s.image pos))

omit [DecidableEq ι] in
theorem bits_codeOf (pos : ι → ℕ) (s : Finset ι) :
    Mask.bits (codeOf pos s) = s.image pos :=
  Classical.choose_spec (Mask.exists_mask _)

abbrev Sides (ι : Type) := Finset ι × Finset ι

noncomputable def rowLE (pos : ι → ℕ) (x y : Sides ι) : Bool :=
  let m := x.1.card + x.2.card
  let n := y.1.card + y.2.card
  decide (m < n ∨ (m = n ∧ (codeOf pos y.1 < codeOf pos x.1 ∨
    (codeOf pos y.1 = codeOf pos x.1 ∧ codeOf pos y.2 ≤ codeOf pos x.2))))

omit [DecidableEq ι] in
theorem code_injective {pos : ι → ℕ} (j : Function.Injective pos) :
    Function.Injective (codeOf pos) := by
  intro a b e
  have i := congrArg Mask.bits e
  rw [bits_codeOf,bits_codeOf] at i
  ext z
  simpa [j.eq_iff] using (show pos z ∈ a.image pos ↔ pos z ∈ b.image pos by rw [i])

omit [DecidableEq ι] in
theorem row_order (pos : ι → ℕ) (xs : List (Sides ι)) :
    (xs.mergeSort (rowLE pos)).Pairwise (fun a b => rowLE pos a b = true) := by
  apply List.pairwise_mergeSort (le := rowLE pos)
  · intro a b c
    simp only [rowLE,decide_eq_true_eq]
    omega
  · intro a b
    simp only [rowLE,Bool.or_eq_true,decide_eq_true_eq]
    omega

noncomputable def groupLE (pos : ι → ℕ) (first : Bool) (a b : Finset ι) : Bool :=
  if first then decide (codeOf pos b ≤ codeOf pos a) else decide (codeOf pos a ≤ codeOf pos b)

omit [DecidableEq ι] in
theorem group_order (pos : ι → ℕ) (first : Bool) (xs : List (Finset ι)) :
    (xs.mergeSort (groupLE pos first)).Pairwise (fun a b => groupLE pos first a b = true) := by
  apply List.pairwise_mergeSort (le := groupLE pos first)
  · intro a b c
    cases first <;> simp [groupLE] <;> omega
  · intro a b
    cases first <;> simp [groupLE] <;> omega

noncomputable def pairs (f : ι → Row ι) (mask S : Finset ι) : List (Sides ι) := by
  classical
  exact S.powerset.toList.flatMap fun a =>
    (((S \ a).powerset.filter fun b => b.Nonempty ∧ b.card < a.card ∧
      ((a ∩ mask).card + (b ∩ mask).card) % 2 = 0 ∧ Negative (equation f a b)).toList.map
        (Prod.mk a))

noncomputable def orderedRows (pos : ι → ℕ) (f : ι → Row ι) (mask S : Finset ι) :=
  ((pairs f mask S).mergeSort (rowLE pos)).map (fun p => equation f p.1 p.2)

theorem orderedRows_perm (pos : ι → ℕ) (f : ι → Row ι) (mask S : Finset ι) :
    (orderedRows pos f mask S).Perm (rows f mask S) := by
  classical
  unfold orderedRows
  apply (List.Perm.map _ (List.mergeSort_perm _ _)).trans
  simp [pairs,rows,List.map_flatMap,Function.comp_def]

theorem orderedRows_bound (pos : ι → ℕ) (f : ι → Row ι) (mask S : Finset ι)
    (k : S.card ≤ 6) : (orderedRows pos f mask S).length < 729 := by
  rw [(orderedRows_perm pos f mask S).length_eq]
  exact below_sentinel f mask S k

noncomputable def ordered (pos : ι → ℕ) (first : Bool) (f : ι → Row ι)
    (mask : Finset ι) (supports : Finset (Finset ι)) : Groups ι :=
  (supports.toList.mergeSort (groupLE pos first)).map (orderedRows pos f mask)

theorem ordered_models (pos : ι → ℕ) (first : Bool) (f : ι → Row ι)
    (mask : Finset ι) (s : Finset (Finset ι)) (x : Point ι) :
    Models x (ordered pos first f mask s) ↔ Models x (encode f mask s) := by
  constructor
  · intro h c i
    obtain ⟨S,j,rfl⟩ := List.mem_map.mp i
    obtain ⟨L,k,z⟩ := h _ (List.mem_map.mpr ⟨S,List.mem_mergeSort.mpr j,rfl⟩)
    exact ⟨L,(orderedRows_perm pos f mask S).mem_iff.mp k,z⟩
  · intro h c i
    obtain ⟨S,j,rfl⟩ := List.mem_map.mp i
    obtain ⟨L,k,z⟩ := h _ (List.mem_map.mpr ⟨S,List.mem_mergeSort.mp j,rfl⟩)
    exact ⟨L,(orderedRows_perm pos f mask S).mem_iff.mpr k,z⟩

theorem ordered_equation (pos : ι → ℕ) (first : Bool) (f : ι → Row ι)
    (mask : Finset ι) (s : Finset (Finset ι)) {c : Group ι} {L : Row ι}
    (i : c ∈ ordered pos first f mask s) (j : L ∈ c) :
    ∃ a b, equation f a b = L := by
  obtain ⟨S,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨a,_,b,_,_,_,_,_,e⟩ := (mem_rows L S).mp
    ((orderedRows_perm pos f mask S).mem_iff.mp j)
  exact ⟨a,b,e⟩

end A404152Lean.Cone
