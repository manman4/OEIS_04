import A404254Lean.IndependentB

/-! An edge of B leaves eight candidates. Its two groups of three
contribute at most one each, with two singletons left. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def b03 : Vertices := {7,10}
def groupL : Vertices := {1,2,16}
def groupR : Vertices := {4,5,19}

theorem middle_edge_data :
    allowed b03 AC = {1,2,4,5,14,16,17,19} ∧
    allowed b03 AC = groupL ∪ groupR ∪ {14,17} ∧
    (∀ x ∈ groupL, edge 10 x = true ∧ ∀ y ∈ groupL, x ≠ y → edge x y = true) ∧
    (∀ x ∈ groupR, edge 7 x = true ∧ ∀ y ∈ groupR, x ≠ y → edge x y = true) := by
  decide +kernel

theorem normalize_edge :
    ∀ s ∈ B.powerset, ¬isolatedRow s → ∃ k ∈ range 7, b03 ⊆ roll s k := by
  decide +kernel

def missed (x : ℕ) := B \ link B x

set_option maxHeartbeats 3000000 in
theorem pair_bijection :
    (∀ x ∈ AC, (missed x).card = 2 ∧ isolatedRow (missed x)) ∧
    (∀ x ∈ AC, ∀ y ∈ AC, missed x = missed y → x = y) ∧
    (∀ p ∈ B.powerset, p.card = 2 → isolatedRow p → ∃ x ∈ AC, missed x = p) := by
  decide +kernel

variable {u s : Vertices} {v : ℕ}

theorem covers_edges (t : ¬G.tri u) (hv : v ∈ u) {x y : ℕ}
    (hx : x ∈ u ∩ B) (hy : y ∈ u ∩ B) (e : G.adj x y) : x ∈ missed v ∨ y ∈ missed v := by
  obtain ⟨xu,xb⟩ := mem_inter.mp hx
  obtain ⟨yu,yb⟩ := mem_inter.mp hy
  by_cases a : x ∈ link B v
  · right
    exact mem_sdiff.mpr ⟨yb,fun b => t ⟨v,hv,x,xu,y,yu,(mem_filter.mp a).2,
      (mem_filter.mp b).2,e⟩⟩
  exact .inl (mem_sdiff.mpr ⟨xb,a⟩)

theorem group_one (t : ¬G.tri u) (hv : v ∈ u)
    (p : ∀ x ∈ s, edge v x = true ∧ ∀ y ∈ s, x ≠ y → edge x y = true) :
    (u ∩ s).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xu,xs⟩ := mem_inter.mp hx
  obtain ⟨yu,ys⟩ := mem_inter.mp hy
  by_contra e
  exact t ⟨v,hv,x,xu,y,yu,(p _ xs).1,(p _ ys).1,(p _ xs).2 _ ys e⟩

theorem remaining_eq (h : u ⊆ allV) : u ∩ AC = u \ B := by
  rw [partition]
  ext x
  simp only [mem_sdiff,mem_inter]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,h e.1,e.2⟩⟩

theorem edge_four (h : u ⊆ allV) (t : ¬G.tri u) (b : b03 ⊆ u ∩ B) :
    (u \ B).card ≤ 4 := by
  obtain ⟨_,e,p,q⟩ := middle_edge_data
  have sb := Subset.trans b (show u ∩ B ⊆ u from inter_subset_left)
  have l := group_one t (sb (show 10 ∈ b03 by decide)) p
  have r := group_one t (sb (show 7 ∈ b03 by decide)) q
  have inc : u ∩ AC ⊆ (u ∩ groupL) ∪ (u ∩ groupR) ∪ {14,17} := by
    intro x hx
    have z := only_allowed t sb hx
    rw [e] at z
    have m := (mem_inter.mp hx).1
    simp only [mem_union,mem_inter,m,true_and] at z ⊢
    exact z
  rw [← remaining_eq h]
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add l r)) (by decide : ({14,17} : Vertices).card ≤ 2)))

theorem few_with_edge (h : u ⊆ allV) (t : ¬G.tri u)
    (b : (u ∩ B).card ≤ 3) (e : ¬isolatedRow (u ∩ B)) : u.card ≤ 7 := by
  obtain ⟨k,_,m⟩ := normalize_edge _ (mem_powerset.mpr inter_subset_right) e
  rw [← roll_B h] at m
  have f := edge_four (roll_sub h k) (roll_thin h t k) m
  have r := (split (roll_sub h k)).2
  rw [roll_B h,roll_size (Subset.trans inter_subset_left h),roll_size h] at r
  omega

end A404254Lean.TwentyOne
