import A403799Lean.Filter30

/-! With one extra triangle each of u and x has total one. -/
namespace A403799
open Finset

def row31 (b p w u x : ℕ) : Prop :=
  (u = 0 ∧ x = 0 ∧ b = w ∧ p+w = 3) ∨
  (u = 0 ∧ x = 1 ∧ b = w+1 ∧ p+w = 2 ∧ 1 ≤ p) ∨
  (u = 1 ∧ x = 0 ∧ b = w+3 ∧ p+w = 1) ∨
  (u = 1 ∧ x = 1 ∧ b = 4 ∧ p = 0 ∧ w = 0)

lemma no_excess {f : Paint} (hf : Valid f) (m : Mark)
    (i : Fin 13) (hu : unmarked f m i = 0) (hp : marks m i = 0) :
    excess f m i = 0 := by
  have z : missing f i = 0 := by unfold unmarked at hu; omega
  have h : ∀ v, baseCount f v i = 0 := by
    intro v
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have g := base_missing f (by decide) hf a
    rw [b] at g
    have := zero_missing g
    omega
  simp [excess,h]

lemma cases31 {b p w u x : ℕ} (hu : u ≤ 1) (hx : x ≤ 1)
    (budget : p + 2*u + x + w = 3) (balance : 2+b+p = 5+u)
    (used : u = 0 → p = 0 → x = 0) : row31 b p w u x := by
  unfold row31
  by_cases h : u = 0 ∧ p = 0
  · have := used h.1 h.2; omega
  · omega

set_option maxHeartbeats 470000 in
theorem filter31 {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (ht : (full f).card = 3) (hb : (allCherries f).card = 31) :
    (∀ i ∈ rest f, row31 (numCenters f i) (marks m i) (spare f i)
      (unmarked f m i) (excess f m i)) ∧
    8 ≤ ((rest f).filter fun i => unmarked f m i = 0 ∧ excess f m i = 0).card := by
  obtain ⟨u,x,_⟩ := totals f m hf hm
  constructor
  · intro i hi
    have a := single_le_sum (s := univ) (f := unmarked f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have b := single_le_sum (s := univ) (f := excess f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have r := row_budget f m hf hm i
    have d := max_defect f m hf hm i hi
    have dd : defect f m i = 1 := by omega
    rw [dd] at r
    exact cases31 (by omega) (by omega) (by omega) (by omega) (no_excess hf m i)
  · have h : ∀ i, 1 ≤ (if unmarked f m i = 0 ∧ excess f m i = 0 then 1 else 0)
        + unmarked f m i + excess f m i := by intro i; split_ifs <;> omega
    have b := sum_le_sum (s := rest f) (fun i _ => h i)
    have a := sum_le_sum_of_subset (f := unmarked f m) (subset_univ (rest f))
    have e := sum_le_sum_of_subset (f := excess f m) (subset_univ (rest f))
    have s : (rest f).card = 10 := by
      rw [rest,card_sdiff_of_subset (subset_univ _),ht,card_univ,Fintype.card_fin]
    rw [sum_add_distrib,sum_add_distrib,← sum_filter] at b
    simp [s] at b
    omega
end A403799
