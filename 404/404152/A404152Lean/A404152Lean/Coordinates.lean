import A404152Lean.Append

/-! Inverse coordinates and the coefficients of a row on each gap. -/
namespace A404152Lean.Cone
open Finset
variable {n : ℕ}

theorem cumulative_zero (x : Point (Fin n)) (h : 0 < n) :
    cumulative ⟨0,h⟩ x = x ⟨0,h⟩ := by
  simp [cumulative,slot,h]

theorem cumulative_step (x : Point (Fin n)) (i : ℕ) (h : i+1 < n) :
    cumulative ⟨i+1,h⟩ x = cumulative ⟨i,Nat.lt_of_succ_lt h⟩ x + x ⟨i+1,h⟩ := by
  simp only [cumulative]
  rw [sum_range_succ _ (i+1),LinearMap.add_apply]
  simp [slot,h]

theorem reads_gaps {x : Point (Fin n)} {v : Fin n → ℤ} (r : Reads cumulative x v) :
    gaps v = x := by
  ext ⟨i,h⟩
  cases i with
  | zero =>
    simpa [gaps,valueAt,h] using (r ⟨0,h⟩).symm.trans (cumulative_zero x h)
  | succ i =>
    have e := cumulative_step x i h
    rw [r _,r _] at e
    simp [gaps,valueAt,h,Nat.lt_of_succ_lt h,e]

theorem cumulative_order {x : Point (Fin n)} (p : Interior x) :
    (∀ i, 0 < cumulative i x) ∧ StrictMono (fun i => cumulative i x) := by
  constructor
  · rintro ⟨i,h⟩
    induction i with
    | zero => rw [cumulative_zero]; exact p _
    | succ i ih =>
      rw [cumulative_step]
      exact add_pos (ih _) (p _)
  · cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have h := cumulative_step x i.val i.succ.isLt
      exact h.symm ▸ lt_add_of_pos_right _ (p i.succ)

theorem gaps_iff (v : Fin n → ℤ) :
    Interior (gaps v) ↔ (∀ i, 0 < v i) ∧ StrictMono v := by
  refine ⟨fun p => ?_,fun h => gaps_interior h.1 h.2⟩
  obtain ⟨a,b⟩ := cumulative_order p
  have r := cumulative_reads v
  constructor
  · intro i
    have q := a i
    rw [r i] at q
    exact_mod_cast q
  · intro i j lt
    have q : cumulative i (gaps v) < cumulative j (gaps v) := b lt
    rw [r i,r j] at q
    exact_mod_cast q

variable {ι : Type} [DecidableEq ι]

theorem old_coefficient (a : Option ι) (f : ι → Row ι) (i j : ι) :
    extendRead a f (some i) (unit (some j)) = f i (unit j) := by
  have e : project a (unit (some j)) = unit j := by ext k; simp [project,unit]
  simp [extendRead,e]

theorem first_free_coefficient (f : ι → Row ι) (i : ι) :
    extendRead none f (some i) (unit none) = 0 := by
  have e : project (ι := ι) none (unit none) = 0 := by ext k; simp [project,unit]
  simp [extendRead,e]

theorem split_coefficient (f : ι → Row ι) (i j : ι) :
    extendRead (some j) f (some i) (unit none) = f i (unit j) := by
  have e : project (some j) (unit none) = unit j := by ext k; simp [project,unit,eq_comm]
  simp [extendRead,e]

theorem newest_coefficient (a : Option ι) (f : ι → Row ι) (j : Option ι) :
    extendRead a f none (unit j) = if j = none then 1 else 0 := by
  simp [extendRead,unit,eq_comm]

omit [DecidableEq ι]

/-- Row sorting and reordering the groups preserve the predicate.
This concerns solutions, not equality of the generated lists of cones. -/
theorem models_permute (x : Point ι) (cs ds : Groups ι) (sortRows : Group ι → Group ι)
    (h : ∀ c ∈ cs, (sortRows c).Perm c) (d : ds.Perm (cs.map sortRows)) :
    Models x ds ↔ Models x cs := by
  constructor
  · intro m c i
    obtain ⟨L,j,e⟩ := m _ (d.mem_iff.mpr (List.mem_map.mpr ⟨c,i,rfl⟩))
    exact ⟨L,(h c i).mem_iff.mp j,e⟩
  · intro m b i
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp (d.mem_iff.mp i)
    obtain ⟨L,j,e⟩ := m c u
    exact ⟨L,(h c u).mem_iff.mpr j,e⟩

theorem permuted_run {x : Point ι} [Fintype ι] {U : Layer ι}
    (valid : ∀ R ∈ U, Valid R) (N : Normalizer ι) (F : FilterRule ι)
    (p : Interior x) (ok : F.allowed x) (cs ds : Groups ι) (sortRows : Group ι → Group ι)
    (h : ∀ c ∈ cs, (sortRows c).Perm c) (d : ds.Perm (cs.map sortRows)) :
    Represents (run N F ds U) x ↔ Represents (run N F cs U) x := by
  rw [run_iff valid ok p,run_iff valid ok p,models_permute x cs ds sortRows h d]

end A404152Lean.Cone

