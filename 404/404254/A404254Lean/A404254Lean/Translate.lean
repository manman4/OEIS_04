import A404254Lean.RowCases

namespace A404254Lean.TwentyOne
open Finset Graph

def roll (s : Vertices) : ℕ → Vertices
  | 0 => s
  | k+1 => (roll s k).image rot

variable {u s : Vertices}

theorem rot_row {x : ℕ} (hx : x ∈ allV) :
    rot x ∈ allV ∧ (rot x ∈ A ↔ x ∈ A) ∧ (rot x ∈ B ↔ x ∈ B) ∧ (rot x ∈ C ↔ x ∈ C) := by
  let i : Fin 21 := ⟨x,mem_range.mp hx⟩
  have l : rot x < 21 := (rot_table i i).2.1
  have e : rot x / 7 = x / 7 := (rot_table i i).2.2.1
  have c : x < 21 := mem_range.mp hx
  simp only [allV,A,B,C,mem_range,mem_sdiff]
  omega

theorem roll_sub (h : u ⊆ allV) (k : ℕ) : roll u k ⊆ allV := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (rot_row (ih hy)).1

theorem roll_size (h : u ⊆ allV) (k : ℕ) : (roll u k).card = u.card := by
  induction k with
  | zero => rfl
  | succ k ih => exact (translation.sub (roll_sub h k)).size.trans ih

theorem roll_thin (h : u ⊆ allV) (t : ¬G.tri u) (k : ℕ) : ¬G.tri (roll u k) := by
  induction k with
  | zero => exact t
  | succ k ih => exact mt (translation.sub (roll_sub h k)).triangles.mp ih

theorem roll_inter (h : u ⊆ allV) (p : ∀ x ∈ allV, rot x ∈ s ↔ x ∈ s) (k : ℕ) :
    roll u k ∩ s = roll (u ∩ s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [roll,roll,← ih]
    ext j
    constructor
    · intro hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem rot (mem_inter.mpr ⟨hx,(p x (roll_sub h k hx)).mp b⟩)
    · intro hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨xu,xs⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem rot xu,(p x (roll_sub h k xu)).mpr xs⟩

theorem roll_A (h : u ⊆ allV) (k : ℕ) : roll u k ∩ A = roll (u ∩ A) k :=
  roll_inter h (fun _ hx => (rot_row hx).2.1) k

theorem roll_B (h : u ⊆ allV) (k : ℕ) : roll u k ∩ B = roll (u ∩ B) k :=
  roll_inter h (fun _ hx => (rot_row hx).2.2.1) k

theorem roll_C (h : u ⊆ allV) (k : ℕ) : roll u k ∩ C = roll (u ∩ C) k :=
  roll_inter h (fun _ hx => (rot_row hx).2.2.2) k

theorem count_rows (h : u ⊆ allV) :
    (u ∩ A).card + (u ∩ B).card + (u ∩ C).card = u.card := by
  have ac : u \ B = (u ∩ A) ∪ (u ∩ C) := by
    ext x
    have := @h x
    simp only [A,B,C,allV,mem_sdiff,mem_range,mem_union,mem_inter] at *
    grind
  have d : Disjoint (u ∩ A) (u ∩ C) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [A,C,allV,mem_sdiff,mem_range,mem_inter] at *
    omega
  have b := (split h).2
  rw [ac,card_union_of_disjoint d] at b
  omega

end A404254Lean.TwentyOne
