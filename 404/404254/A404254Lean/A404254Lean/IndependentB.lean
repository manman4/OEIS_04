import A404254Lean.FourInC

/-! Independent selections of the middle row. Each displayed C-list
removes the common neighbours of all selected edges in A and A-B. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def b01 : Vertices := {7,8}
def b02 : Vertices := {7,9}
def b012 : Vertices := {7,8,9}

def isolatedRow (s : Vertices) : Prop := ∀ x ∈ s, link s x = ∅
instance isoDec (s : Vertices) : Decidable (isolatedRow s) := by
  unfold isolatedRow; infer_instance

set_option maxHeartbeats 4000000 in
theorem independent_shapes :
    ∀ s ∈ B.powerset, 2 ≤ s.card → isolatedRow s →
      ∃ k ∈ range 7, roll s k = b01 ∨ roll s k = b02 ∨ roll s k = b012 := by
  decide +kernel

def triplesA (s : Vertices) := A.powerset.filter fun a => a.card = 3 ∧ thinLink (s ∪ a)

set_option maxHeartbeats 4000000 in
theorem five_rows :
    triplesA b01 = {{0,2,3},{0,2,4},{1,2,4},{1,2,5},{2,3,6}} ∧
    triplesA b02 = {{2,3,6}} ∧ triplesA b012 = {{2,3,6}} := by
  decide +kernel

theorem c_candidates :
    allowed (b01 ∪ {0,2,3}) C = {16,19} ∧
    allowed (b01 ∪ {0,2,4}) C = {16,20} ∧
    allowed (b01 ∪ {1,2,4}) C = {15,17,20} ∧
    allowed (b01 ∪ {1,2,5}) C = {14,17} ∧
    allowed (b01 ∪ {2,3,6}) C = {15,19} ∧
    allowed (b02 ∪ {2,3,6}) C = {15,16} ∧
    allowed (b012 ∪ {2,3,6}) C = {15} ∧
    ¬thinLink {7,17,20} := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem c_for_triple :
    (C.powerset.filter fun c => c.card = 3 ∧ thinLink (b012 ∪ c)) = {{15,16,17}} ∧
    allowed (b012 ∪ {15,17}) A = {4,6} ∧ allowed (b012 ∪ {15,16,17}) A = {4} ∧ ¬thinLink {8,4,6} := by
  decide +kernel

def Cap (s r : Vertices) (n : ℕ) : Prop :=
  ∀ v ∈ (allowed s r).powerset, thinLink (s ∪ v) → v.card ≤ n

set_option maxHeartbeats 4000000 in
theorem three_a_limit (s : Vertices) (hs : s = b01 ∨ s = b02 ∨ s = b012) :
    ∀ v ∈ triplesA s, Cap (s ∪ v) C (4-s.card) := by
  rcases hs with rfl|rfl|rfl
  · rw [five_rows.1]; unfold Cap; decide +kernel
  · rw [five_rows.2.1]; unfold Cap; decide +kernel
  · rw [five_rows.2.2]; unfold Cap; decide +kernel

variable {s u r : Vertices} {n : ℕ}

theorem cap_bound (t : ¬G.tri u) (sub : s ⊆ u) (c : Cap s r n) :
    (u ∩ r).card ≤ n :=
  c _ (mem_powerset.mpr (only_allowed t sub))
    (subset_thin t (union_subset sub inter_subset_left))

theorem three_c_limit (t : ¬G.tri u) (b : u ∩ B = b012)
    (c : (u ∩ C).card = 3) : (u ∩ A).card ≤ 1 := by
  have sub : b012 ⊆ u := b ▸ (show u ∩ B ⊆ u from inter_subset_left)
  have d : u ∩ C ∈ (C.powerset.filter fun w => w.card = 3 ∧ thinLink (b012 ∪ w)) :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,c,
      subset_thin t (union_subset sub inter_subset_left)⟩
  rw [c_for_triple.1,mem_singleton] at d
  have sub' : ({15,16,17} : Vertices) ⊆ u := d ▸ (show u ∩ C ⊆ u from inter_subset_left)
  apply cap_bound t (union_subset sub sub')
  unfold Cap
  decide +kernel

theorem independent_count (h : u ⊆ allV) (t : ¬G.tri u)
    (b : u ∩ B = b01 ∨ u ∩ B = b02 ∨ u ∩ B = b012) : u.card ≤ 7 := by
  have q : (u ∩ B).card = 2 ∨ ((u ∩ B).card = 3 ∧ u ∩ B = b012) := by
    rcases b with e|e|e <;> rw [e] <;> decide
  have k := count_rows h
  have a := a_three t (by omega)
  have l := (row_sizes t).2
  by_cases e : (u ∩ C).card = 4
  · exact c_four h t e
  by_cases j : (u ∩ A).card = 3
  · have sub : (u ∩ B) ∪ (u ∩ A) ⊆ u := union_subset inter_subset_left inter_subset_left
    have m : u ∩ A ∈ triplesA (u ∩ B) :=
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,j,subset_thin t sub⟩
    have := cap_bound t sub (three_a_limit _ b _ m)
    omega
  rcases q with d|⟨d,f⟩
  · omega
  by_cases z : (u ∩ C).card = 3
  · have := three_c_limit t f z; omega
  omega

theorem independent_middle (h : u ⊆ allV) (t : ¬G.tri u) (n : 2 ≤ (u ∩ B).card)
    (i : isolatedRow (u ∩ B)) : u.card ≤ 7 := by
  obtain ⟨k,_,e⟩ := independent_shapes _ (mem_powerset.mpr inter_subset_right) n i
  rw [← roll_size h k]
  exact independent_count (roll_sub h k) (roll_thin h t k) (by rw [roll_B h]; exact e)

end A404254Lean.TwentyOne
