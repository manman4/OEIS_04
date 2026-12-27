import A404152Lean.Insertion

/-! The subset-sum table. The zero entry in a fresh table means unseen.
Only nonempty subsets are sent to the comparison step. -/
namespace A404152Lean
open Finset

/-- Read the input from the largest index downwards. -/
def subsets : List ℤ → List (Finset ℤ)
  | [] => [∅]
  | x :: xs => subsets xs ++ (subsets xs).map (insert x)

theorem mem_subsets {B : Finset ℤ} {xs : List ℤ} :
    B ∈ subsets xs ↔ B ⊆ xs.toFinset := by
  induction xs generalizing B with
  | nil => simp [subsets]
  | cons x xs ih =>
    rw [subsets,List.mem_append,List.mem_map,List.toFinset_cons,ih]
    constructor
    · rintro (s | ⟨T,t,rfl⟩)
      · exact s.trans (subset_insert _ _)
      · exact insert_subset_insert x (ih.mp t)
    · intro s
      by_cases b : x ∈ B
      · exact Or.inr ⟨B.erase x,ih.mpr (fun y hy =>
          (mem_insert.mp (s (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1),
          insert_erase b⟩
      · exact Or.inl (fun y hy => (mem_insert.mp (s hy)).resolve_left (by
          intro e; exact b (e ▸ hy)))

theorem subset_unique {x : ℤ} {xs : List ℤ} (d : x ∉ xs)
    {U V : Finset ℤ} (u : U ∈ subsets xs) (v : V ∈ subsets xs) :
    insert x U ≠ V ∧ (insert x U = insert x V ↔ U = V) := by
  have a : x ∉ U := fun i => d (List.mem_toFinset.mp (mem_subsets.mp u i))
  have b : x ∉ V := fun i => d (List.mem_toFinset.mp (mem_subsets.mp v i))
  refine ⟨fun e => b (e ▸ mem_insert_self x U),?_,congrArg _⟩
  intro e
  simpa [a,b] using congrArg (fun S : Finset ℤ => S.erase x) e

theorem subset_step {x : ℤ} {xs : List ℤ} (d : x ∉ xs)
    {U : Finset ℤ} (u : U ∈ subsets xs) :
    (insert x U).sum id = U.sum id + x ∧ (insert x U).card = U.card + 1 := by
  have a : x ∉ U := fun i => d (List.mem_toFinset.mp (mem_subsets.mp u i))
  rw [sum_insert a,card_insert_of_notMem a,id_eq,add_comm]
  exact ⟨rfl,rfl⟩

abbrev Table := ℤ → ℕ

def Fits (t : Table) (U : Finset ℤ) : Prop :=
  t (U.sum id) = 0 ∨ t (U.sum id) = U.card

def Matches (U V : Finset ℤ) : Prop :=
  U.sum id = V.sum id → U.card = V.card

def writeSize (t : Table) (U : Finset ℤ) : Table :=
  fun z => if z = U.sum id then U.card else t z

def Scan (t : Table) : List (Finset ℤ) → Prop
  | [] => True
  | U :: us => Fits t U ∧ Scan (writeSize t U) us

theorem fits_write {t : Table} {U V : Finset ℤ} (h : Fits t U) (n : U.Nonempty) :
    Fits (writeSize t U) V ↔ Fits t V ∧ Matches U V := by
  unfold Fits Matches writeSize at *
  have c := card_pos.mpr n
  by_cases e : V.sum id = U.sum id
  · rw [if_pos e,e]
    omega
  · rw [if_neg e]
    exact ⟨fun h => ⟨h,fun eq => (e eq.symm).elim⟩,And.left⟩

theorem scan_iff (t : Table) (us : List (Finset ℤ))
    (n : ∀ U ∈ us, U.Nonempty) :
    Scan t us ↔ (∀ U ∈ us, Fits t U) ∧ ∀ U ∈ us, ∀ V ∈ us, Matches U V := by
  induction us generalizing t with
  | nil => simp [Scan]
  | cons U us ih =>
    have u := n U (by simp)
    have v : ∀ V ∈ us, V.Nonempty := fun _ i => n _ (List.mem_cons_of_mem _ i)
    rw [Scan,ih _ v]
    constructor
    · rintro ⟨f,g,j⟩
      have eq := fun V i => (fits_write f u).mp (g V i)
      constructor
      · intro V i
        rcases List.mem_cons.mp i with rfl | a
        · exact f
        · exact (eq V a).1
      · intro X i Y l
        rcases List.mem_cons.mp i with rfl | a <;> rcases List.mem_cons.mp l with rfl | b
        · exact fun _ => rfl
        · exact (eq _ b).2
        · exact fun e => ((eq _ a).2 e.symm).symm
        · exact j _ a _ b
    · rintro ⟨f,g⟩
      have a := f U (by simp)
      exact ⟨a,fun V i => (fits_write a u).mpr
        ⟨f V (by simp [i]),g U (by simp) V (by simp [i])⟩,
        fun X i Y j => g X (by simp [i]) Y (by simp [j])⟩

def nonemptySubsets (xs : List ℤ) := (subsets xs).filter (fun U => decide (0 < U.card))

theorem mem_nonempty {xs : List ℤ} {U : Finset ℤ} :
    U ∈ nonemptySubsets xs ↔ U ⊆ xs.toFinset ∧ U.Nonempty := by
  simp [nonemptySubsets,mem_subsets,card_pos]

theorem direct_iff (xs : List ℤ) :
    Scan (fun _ => 0) (nonemptySubsets xs) ↔ Good xs.toFinset := by
  rw [scan_iff _ _ (fun _ i => (mem_nonempty.mp i).2)]
  constructor
  · exact fun h _ _ s t u v => h.2 _ (mem_nonempty.mpr ⟨s,u⟩) _ (mem_nonempty.mpr ⟨t,v⟩)
  · intro g
    refine ⟨fun _ _ => Or.inl rfl,?_⟩
    intro U u V v
    obtain ⟨s,i⟩ := mem_nonempty.mp u
    obtain ⟨t,j⟩ := mem_nonempty.mp v
    exact g s t i j

end A404152Lean
