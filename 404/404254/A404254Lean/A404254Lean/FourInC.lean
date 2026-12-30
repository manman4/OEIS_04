import A404254Lean.Translate

/-! The two translation classes when four vertices of C are present. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def consecutive : Vertices := {14,15,16,17}
def alternating : Vertices := {14,16,18,20}

set_option maxHeartbeats 4000000 in
theorem a_with_b :
    ∀ s ∈ A.powerset, s.card = 4 → thinLink s → ∀ j ∈ B, ¬eligible s j := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem four_shapes :
    ∀ s ∈ C.powerset, s.card = 4 → thinLink s →
      ∃ k ∈ range 7, roll s k = consecutive ∨ roll s k = alternating := by
  decide +kernel

theorem consecutive_table :
    allowed consecutive A = {3,4,5,6} ∧ allowed consecutive B = {7,8} ∧
    allowed (insert 7 consecutive) A = {4,6} ∧ allowed (insert 8 consecutive) A = {3,5} := by
  decide +kernel

theorem alternating_table :
    allowed alternating A = {0,1,2,3,5} ∧ allowed alternating B = {7,11} ∧
    allowed (insert 7 alternating) A = {0,1,2} ∧ allowed (insert 11 alternating) A = {3,5} := by
  decide +kernel

def completion (s : Vertices) : Prop :=
  ∀ b ∈ (allowed s B).powerset, ∀ a ∈ (allowed (s ∪ b) A).powerset,
    thinLink (s ∪ b ∪ a) → a.card + b.card ≤ 3 ∧ (b.card = 2 → a = ∅)

set_option maxHeartbeats 4000000 in
theorem four_table (s : Vertices) (e : s = consecutive ∨ s = alternating) : completion s := by
  rcases e with rfl|rfl <;> unfold completion <;> decide +kernel

variable {u : Vertices}

theorem a_three (t : ¬G.tri u) (b : 0 < (u ∩ B).card) : (u ∩ A).card ≤ 3 := by
  obtain ⟨j,hj⟩ := card_pos.mp b
  obtain ⟨ju,jb⟩ := mem_inter.mp hj
  have := (row_sizes t).1
  by_contra! z
  exact a_with_b (u ∩ A) (mem_powerset.mpr inter_subset_right) (by omega)
    (subset_thin t inter_subset_left) j jb (can_add t inter_subset_left ju)

theorem normalized_four (h : u ⊆ allV) (t : ¬G.tri u)
    (e : u ∩ C = consecutive ∨ u ∩ C = alternating) : u.card ≤ 7 := by
  have sb := only_allowed (r:=B) (s:=u ∩ C) t inter_subset_left
  have sub : u ∩ C ∪ u ∩ B ⊆ u := union_subset inter_subset_left inter_subset_left
  have sa := only_allowed (r:=A) t sub
  have r := four_table _ e _ (mem_powerset.mpr sb) _ (mem_powerset.mpr sa)
    (subset_thin t (union_subset sub inter_subset_left))
  have := count_rows h
  have := (row_sizes t).2
  omega

theorem c_four (h : u ⊆ allV) (t : ¬G.tri u) (c : (u ∩ C).card = 4) : u.card ≤ 7 := by
  obtain ⟨k,_,e⟩ := four_shapes _ (mem_powerset.mpr inter_subset_right) c
    (subset_thin t inter_subset_left)
  rw [← roll_size h k]
  exact normalized_four (roll_sub h k) (roll_thin h t k) (by rw [roll_C h]; exact e)

theorem small_b (h : u ⊆ allV) (t : ¬G.tri u) (b : (u ∩ B).card ≤ 1) : u.card ≤ 7 := by
  by_cases c : (u ∩ C).card = 4
  · exact c_four h t c
  obtain ⟨r,s⟩ := row_sizes t
  have := count_rows h
  by_cases z : 0 < (u ∩ B).card
  · have := a_three t z; omega
  omega

end A404254Lean.TwentyOne
