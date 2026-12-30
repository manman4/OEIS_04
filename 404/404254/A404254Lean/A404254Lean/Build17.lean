import A404254Lean.Growth

/-! The vertex labels and joins used by build17. The two rows are
0..4 and 5..9. The poles are 10 and 11, the outside vertices 12..16. -/
namespace A404254Lean.Seventeen
open Finset Graph

def base : Vertices := range 12
def top : Vertices := range 17
def extra : Vertices := top \ base

def bow (x y : ℕ) : Bool :=
  (x < 5 && (y == (x+1)%5 || y == 5+(x+2)%5 || y == 5+(x+3)%5 || y == 10)) ||
  (5 ≤ x && x < 10 && (y == 5+(x+1)%5 || y == 11))

def ico (x y : ℕ) : Bool := x != y && (bow x y || bow y x)

def holes (x : ℕ) : Vertices :=
  if x = 12 then {10,1,2} else if x = 13 then {11,6,7}
  else if x = 14 then {10,3,4} else if x = 15 then {11,8,9} else ∅

def added (x y : ℕ) : Bool :=
  (x == 10 && y == 11) || (x == 12 && y == 13) || (x == 14 && y == 15) ||
    (12 ≤ x && x < 17 && y < 12 && decide (y ∉ holes x))

def edge (x y : ℕ) : Bool := ico x y || (x != y && (added x y || added y x))

def I : Graph where
  adj x y := ico x y
  symm := by intro x y; simp [ico,ne_comm,or_comm]
  loop := by intro x; simp [ico]

def H : Graph where
  adj x y := edge x y
  symm := by intro x y; simp [edge,ico,ne_comm,or_comm]
  loop := by intro x; simp [edge,ico]

variable {x y : ℕ}

theorem core_edges (hx : x ∈ base) (hy : y ∈ base) :
    H.adj x y ↔ I.adj x y ∨ (x = 10 ∧ y = 11) ∨ (x = 11 ∧ y = 10) := by
  simp only [base,mem_range] at hx hy
  change edge x y = true ↔ ico x y = true ∨ _
  simp [edge,added]
  grind

theorem between (hx : x ∈ extra) (hy : y ∈ base) : H.adj x y ↔ y ∉ holes x := by
  simp only [extra,base,top,mem_sdiff,mem_range,not_lt] at hx hy
  change edge x y = true ↔ _
  simp [edge,ico,added,bow]
  grind

theorem outside_edge (hx : x ∈ extra) (hy : y ∈ extra) :
    H.adj x y ↔ (x = 12 ∧ y = 13) ∨ (x = 13 ∧ y = 12) ∨
      (x = 14 ∧ y = 15) ∨ (x = 15 ∧ y = 14) := by
  simp only [extra,base,top,mem_sdiff,mem_range,not_lt] at hx hy
  change edge x y = true ↔ _
  simp [edge,ico,added,bow]
  grind

theorem base_top : base ⊆ top := range_mono (by decide)

theorem extra_eq : extra = {12,13,14,15,16} := by
  ext x
  simp only [extra,base,top,mem_sdiff,mem_range,mem_insert,mem_singleton]
  omega

theorem inner_edge {i j} (h : I.adj i j) : H.adj i j :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

theorem reduced {s : Vertices} (h : ¬H.tri s) : ¬I.tri s := by
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
  exact h ⟨a,ha,b,hb,c,hc,inner_edge ab,inner_edge ac,inner_edge bc⟩

end A404254Lean.Seventeen
