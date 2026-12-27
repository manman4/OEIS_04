import A404152Lean.Direct

/-! Enumeration in increasing index order and the direct subset test. -/
namespace A404152Lean
open Finset

def chooseSets : List ℤ → ℕ → List (Finset ℤ)
  | _, 0 => [∅]
  | [], _+1 => []
  | x :: xs, k+1 => (chooseSets xs k).map (insert x) ++ chooseSets xs (k+1)

variable {xs : List ℤ} {k : ℕ} {B : Finset ℤ}

theorem mem_choose (d : xs.Nodup) :
    B ∈ chooseSets xs k ↔ B ⊆ xs.toFinset ∧ B.card = k := by
  induction xs generalizing B k with
  | nil => cases k <;> simp [chooseSets]
           rintro rfl; simp
  | cons x xs ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp d
    cases k with
    | zero => simp [chooseSets]; rintro rfl; simp
    | succ k =>
      rw [chooseSets,List.mem_append,List.mem_map,List.toFinset_cons]
      constructor
      · rintro (⟨U,i,rfl⟩ | j)
        · obtain ⟨s,c⟩ := (ih h).mp i
          have u : x ∉ U := fun a => n (List.mem_toFinset.mp (s a))
          exact ⟨insert_subset_insert x s,by rw [card_insert_of_notMem u,c]⟩
        · obtain ⟨s,c⟩ := (ih h).mp j
          exact ⟨s.trans (subset_insert _ _),c⟩
      · rintro ⟨s,c⟩
        by_cases i : x ∈ B
        · refine Or.inl ⟨B.erase x,(ih h).mpr ⟨?_,?_⟩,insert_erase i⟩
          · intro y j
            exact (mem_insert.mp (s (mem_of_mem_erase j))).resolve_left (mem_erase.mp j).1
          · rw [card_erase_of_mem i,c]; omega
        · exact Or.inr ((ih h).mpr ⟨fun y j => (mem_insert.mp (s j)).resolve_left
            (fun e => i (e ▸ j)),c⟩)

theorem choose_nodup (d : xs.Nodup) : (chooseSets xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [chooseSets]
  | cons x xs ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp d
    cases k with
    | zero => simp [chooseSets]
    | succ k =>
      rw [chooseSets,List.nodup_append']
      have sub : ∀ {j U}, U ∈ chooseSets xs j → U ∈ subsets xs :=
        fun i => mem_subsets.mpr ((mem_choose h).mp i).1
      refine ⟨List.Nodup.map_on ?_ (ih h),ih h,?_⟩
      · exact fun _ i _ j => (subset_unique n (sub i) (sub j)).2.mp
      · intro V v w
        obtain ⟨U,i,rfl⟩ := List.mem_map.mp v
        exact (subset_unique n (sub i) (sub w)).1 rfl

theorem too_short (d : xs.Nodup) (lt : xs.length < k) : chooseSets xs k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro U i
  obtain ⟨s,c⟩ := (mem_choose d).mp i
  have b := card_le_card s
  rw [List.toFinset_card_of_nodup d,c] at b
  omega

theorem some_iff (d : xs.Nodup) (test : Finset ℤ → Bool) :
    (chooseSets xs k).any test = true ↔ ∃ U ∈ xs.toFinset.powersetCard k, test U = true := by
  simp only [List.any_eq_true,mem_choose d,mem_powersetCard]

theorem direct_has (d : xs.Nodup) :
    Has xs.toFinset k ↔ ∃ U ∈ chooseSets xs k, Scan (fun _ => 0) (nonemptySubsets U.toList) := by
  simp only [direct_iff,toList_toFinset,mem_choose d,Has,and_assoc]

end A404152Lean
