import A404152Lean.Visit

/-! Unit differences correspond to the initial staircase generators. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unit (i : ι) : Point ι := fun j => if j = i then 1 else 0
def initial (ι : Type) [DecidableEq ι] : Rays ι := Set.range (unit (ι := ι))

omit [Fintype ι] in
theorem initial_nn (x : Point ι) (i : x ∈ initial ι) : NN x := by
  obtain ⟨u,rfl⟩ := i
  intro j
  unfold unit
  split <;> simp

theorem initial_exact (x : Point ι) : Hull (initial ι) x ↔ NN x := by
  refine ⟨fun h => h.nn initial_nn,fun p => ?_⟩
  have h : ∀ s : Finset ι, Hull (initial ι) (∑ i ∈ s, x i • unit i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact .zero
    | @insert i s n ih =>
      rw [sum_insert n]
      exact .add (.mul (p i) (.ray ⟨i,rfl⟩)) ih
  have eq : ∑ i : ι, x i • unit i = x := by
    ext j
    simp [sum_apply,Pi.smul_apply,unit]
  have t := h univ
  rwa [eq] at t

theorem initial_valid : Valid (initial ι) := by
  refine ⟨regular_of_rows ∅ ?_,?_,Set.finite_range _⟩
  · intro z; simp [initial_exact]
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,mem_supp.mpr (by simp [unit])⟩

theorem initial_run (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι)
    {x : Point ι} (a : F.allowed x) (p : Interior x) :
    Represents (run N F cs {initial ι}) x ↔ Models x cs := by
  have v : ∀ R ∈ ({initial ι} : Layer ι), Valid R := by
    rintro R (rfl : R = initial ι)
    exact initial_valid
  rw [run_iff v a p]
  exact and_iff_right ⟨_,rfl,(initial_exact x).mpr (fun i => (p i).le)⟩

theorem exclude_initial {N : Normalizer ι} {F : FilterRule ι} {cs : Groups ι}
    (empty : run N F cs {initial ι} = ∅) {x : Point ι}
    (a : F.allowed x) (p : Interior x) : ¬ Models x cs := by
  intro m
  obtain ⟨S,i,_⟩ := (initial_run N F cs a p).mpr m
  rw [empty] at i
  exact i

end A404152Lean.Cone
