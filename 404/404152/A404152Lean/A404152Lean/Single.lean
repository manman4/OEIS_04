import A404152Lean.Ordered
import A404152Lean.SearchOrder

/-! Reduction of the three single-group bounds to empty output tests. -/
namespace A404152Lean.Cone
open Finset
variable {n k : ℕ}

theorem cumulative_ones : ReadsOnes (cumulative (n := n)) := by
  cases n with
  | zero => exact ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n =>
    refine ⟨unit 0,initial_nn _ ⟨0,rfl⟩,fun i => ?_⟩
    simp [cumulative_unit]

theorem cumulative_coefficient (a b : Finset (Fin n)) (j : Fin n) :
    equation cumulative a b (unit j) =
      (∑ i ∈ a, if j ≤ i then (1 : ℚ) else 0) - ∑ i ∈ b, if j ≤ i then 1 else 0 := by
  simp only [equation_apply,cumulative_unit]

noncomputable def single (N : Normalizer (Fin n)) (F : FilterRule (Fin n))
    (mask : Finset (Fin n)) (k : ℕ) : Layer (Fin n) :=
  run N F (ordered Fin.val true cumulative mask (univ.powersetCard k)) {initial _}

theorem single_iff (N : Normalizer (Fin n)) {F : FilterRule (Fin n)}
    {mask : Finset (Fin n)} {v : Fin n → ℤ} (ok : F.allowed (gaps v))
    (p : Interior (gaps v)) (j : Function.Injective v) (m : Compatible mask v) (k : ℕ) :
    Represents (single N F mask k) (gaps v) ↔ Clauses (entries v) k := by
  rw [single,initial_run N F _ ok p,ordered_models]
  exact allGroups_iff cumulative_ones p (cumulative_reads v) j m k

theorem bound_of_empty {N : Normalizer (Fin n)}
    (empty : single N (unrestricted _) ∅ k = ∅) : PositiveBound n k := by
  intro A card pos
  obtain ⟨v,j,e,p⟩ := ordered_entries card pos
  by_contra bad
  have cl := (clauses_iff pos k).mpr bad
  rw [← e] at cl
  obtain ⟨R,i,_⟩ := (single_iff N (F := unrestricted _) (mask := ∅)
    trivial p j (.inl rfl) k).mpr cl
  rw [empty] at i
  exact i

def allOddRule (n : ℕ) [NeZero n] : FilterRule (Fin n) :=
  parityRule cumulative (· ∈ (univ : Finset (Fin n))) ⟨0,mem_univ _⟩

theorem odd_of_empty {N : Normalizer (Fin 9)}
    (empty : single N (allOddRule 9) univ 6 = ∅) : OddBound := by
  intro A card pos odd
  obtain ⟨v,j,e,p⟩ := ordered_entries card pos
  have pat : Pattern (· ∈ (univ : Finset (Fin 9))) v := by
    intro i
    exact iff_of_true (mem_univ _) (odd _ (by rw [← e]; exact mem_image_of_mem v (mem_univ i)))
  have ok : (allOddRule 9).allowed (gaps v) := ⟨v,cumulative_reads v,pat⟩
  by_contra bad
  have cl := (clauses_iff pos 6).mpr bad
  rw [← e] at cl
  obtain ⟨R,i,_⟩ := (single_iff N ok p j (mask := univ) (.inr pat) 6).mpr cl
  rw [empty] at i
  exact i

/-- Each hypothesis specifies an initial run and its entire output. -/
structure SingleChecks : Prop where
  six : ∃ N : Normalizer (Fin 6), single N (unrestricted _) ∅ 4 = ∅
  ten : ∃ N : Normalizer (Fin 10), single N (unrestricted _) ∅ 5 = ∅
  nine : ∃ N : Normalizer (Fin 9), single N (allOddRule 9) univ 6 = ∅

theorem SingleChecks.bounds (s : SingleChecks) :
    PositiveBound 6 4 ∧ PositiveBound 10 5 ∧ OddBound :=
  ⟨s.six.elim fun _ e => bound_of_empty e,
   s.ten.elim fun _ e => bound_of_empty e,
   s.nine.elim fun _ e => odd_of_empty e⟩

theorem interval_of_checks (s : SingleChecks) (cover : RayCoverage) (upper : UpperChecks)
    {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 43) : h n = value n := by
  obtain ⟨six,ten,nine⟩ := s.bounds
  exact on_interval six ten nine cover upper lo hi

end A404152Lean.Cone
