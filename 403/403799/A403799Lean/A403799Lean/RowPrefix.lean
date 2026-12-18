import A403799Lean.GeneratedRows

/-! The inner DFS builds one row. Each arm costs zero, a singleton
edge costs one defect-third, and each star contributes the costs below. -/
namespace A403799
open Finset

def flagCost (a : RawRow) (v : Point) := if v ∈ a.marks then 1 else 0
def partU (a : RawRow) (v : Point) := if v ∈ a.marks then 0 else 1
def partX (a : RawRow) (v : Point) := (a.stars v).card - 2 * flagCost a v
def partD (a : RawRow) (v : Point) :=
  if v ∈ a.marks then (a.stars v).card - 1 else (a.stars v).card + 2

def WithinRow (a : RawRow) (r D : ℕ) :=
  (∑ v ∈ a.missingPts, partU a v) = uCost a ∧
  (∑ v ∈ a.missingPts, partX a v) = xCost a ∧
  (∑ v ∈ a.missingPts, partD a v) + a.singles.card = cost3 a ∧
  ∀ H ⊆ a.missingPts, ∀ W ⊆ a.singles,
    (∑ v ∈ H, partD a v) + W.card ≤ 3*D ∧
    (∑ v ∈ H, partU a v) ≤ r ∧ (∑ v ∈ H, partX a v) ≤ r

theorem within_row {T X W r D a} (h : Generated T X W r D a)
    (lo : ∀ v ∈ a.marks, 2 ≤ (a.stars v).card) : WithinRow a r D := by
  have flags : ∑ v ∈ a.missingPts, flagCost a v = a.marks.card := by
    have eq : a.missingPts.filter (· ∈ a.marks) = a.marks := by
      ext v; exact mem_filter.trans (and_iff_right_of_imp (fun hv => h.marked hv))
    simp only [flagCost,← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have u : ∑ v ∈ a.missingPts, partU a v = uCost a := by
    have t (v) (_ : v ∈ a.missingPts) : flagCost a v + partU a v = 1 := by
      unfold flagCost partU; split <;> rfl
    have e := sum_congr rfl t
    rw [sum_add_distrib,flags,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e
    unfold uCost; omega
  have x : ∑ v ∈ a.missingPts, partX a v = xCost a := by
    have t (v) (_ : v ∈ a.missingPts) :
        2 * flagCost a v + partX a v = (a.stars v).card := by
      unfold partX flagCost
      split
      · have := lo v ‹_›; omega
      · omega
    have e := sum_congr rfl t
    rw [sum_add_distrib,← mul_sum,flags] at e
    have all : (∑ v ∈ a.missingPts, (a.stars v).card) = weight a :=
      sum_subset (subset_univ _) (fun v _ hv => by rw [h.unused v hv,card_empty])
    rw [all] at e
    unfold xCost; omega
  have d : (∑ v ∈ a.missingPts, partD a v) + a.singles.card = cost3 a := by
    have t (v) (_ : v ∈ a.missingPts) :
        partD a v = flagCost a v + 2 * partU a v + partX a v := by
      unfold partD partX partU flagCost
      split
      · have := lo v ‹_›; omega
      · omega
    rw [sum_congr rfl t,sum_add_distrib,sum_add_distrib,← mul_sum,flags,u,x,cost3]
  refine ⟨u,x,d,?_⟩
  intro H sub S ss
  have ds := sum_le_sum_of_subset (f := partD a) sub
  have us := sum_le_sum_of_subset (f := partU a) sub
  have xs := sum_le_sum_of_subset (f := partX a) sub
  have := card_le_card ss
  obtain ⟨up,xp,_,_,bd,eq⟩ := h.budget
  omega

theorem prefix_projection {f : Paint} {m : Mark} (hf : Valid f) (h : Candidate15 f m)
    {i} (hi : i ∈ rest f) :
    WithinRow (raw f m i) ((allCherries f).card-30) ((full f).card-2) := by
  have gen := generated_rows hf h hi
  apply within_row gen
  intro v hv
  have e : m v = i := (mem_filter.mp (show v ∈ univ.filter fun w => m w = i from hv)).2
  rw [bottom_count hf]
  exact ((h.bounds i hi v (gen.marked hv)).1 e).1

end A403799
