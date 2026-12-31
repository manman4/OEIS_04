import A404254Lean.Term25.Odd
import A404254Lean.Term25.Enumeration

/-! Four positions and the last two-pattern obstruction. -/
namespace A404254Lean.Term25
open Finset Graph Mask
open scoped Classical
variable {G T : Graph} {s C P Q : Vertices}

theorem two_positions : ∀ i : Fin 16,
    (bits 4 i.val).card = 2 ↔ i.val ∈ ([3,5,6,9,10,12] : List ℕ) := by decide +kernel

theorem three_positions : ∀ i : Fin 16,
    (bits 4 i.val).card = 3 ↔ i.val ∈ ([7,11,13,14] : List ℕ) := by decide +kernel

theorem complementary_positions : ∀ i : Fin 16, (bits 4 i.val).card = 2 →
    ∃ j : Fin 16, j.val ∈ ([3,5,9] : List ℕ) ∧ (i.val = j.val ∨ i.val = 15-j.val) ∧
      bits 4 (15-j.val) = range 4 \ bits 4 j.val := by decide +kernel

theorem covered_positions (n : C.card = 4)
    (l : ∀ z ∈ C, 5 ≤ (G.nbr s z).card)
    (p : P ⊆ C) (q : Q ⊆ C) (a : P.card = 2) (b : Q.card = 2)
    (w : ∀ x ∈ s \ C, G.nbr C x = ∅ ∨ G.nbr C x = P ∨ G.nbr C x = Q) :
    P ∪ Q = C ∧ Disjoint P Q ∧ C \ P = Q := by
  have e : P ∪ Q = C := by
    apply Subset.antisymm (union_subset p q)
    intro z m
    by_contra o
    have sub : G.nbr s z ⊆ C.erase z := by
      intro i hi
      obtain ⟨u,g⟩ := mem_filter.mp hi
      refine mem_erase.mpr ⟨(Graph.ne g).symm,?_⟩
      by_contra k
      have j : z ∈ G.nbr C i := mem_filter.mpr ⟨m,G.symm g⟩
      rcases w i (mem_sdiff.mpr ⟨u,k⟩) with c|c|c
      · rw [c] at j
        exact notMem_empty _ j
      · exact o (mem_union_left Q (c ▸ j))
      · exact o (mem_union_right P (c ▸ j))
    have t := (l z m).trans (card_le_card sub)
    rw [card_erase_of_mem m,n] at t
    omega
  have t := card_union_add_card_inter P Q
  rw [e] at t
  have d : Disjoint P Q := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨e,d,?_⟩
  ext i
  rw [← e,mem_sdiff,mem_union]
  exact ⟨fun r => r.1.resolve_left r.2,fun r => ⟨.inr r,fun z => disjoint_left.mp d z r⟩⟩

def keyPair (row : ℕ → ℕ) (P : Vertices) : ℕ → ℕ :=
  fun m => (P.filter fun z => row z = m).card

/-- Use multiplicities, so two copies of a mask are not collapsed. -/
theorem pair_count (row : ℕ → ℕ) {x y : ℕ} (h : x ≠ y) (m : ℕ) :
    keyPair row {x,y} m = (if row x = m then 1 else 0) + (if row y = m then 1 else 0) := by
  unfold keyPair
  by_cases a : row x = m <;> by_cases b : row y = m <;> simp [filter_insert,filter_singleton,a,b,h]

theorem pair_order (row : ℕ → ℕ) (x y : ℕ) : keyPair row {x,y} = keyPair row {y,x} := by
  rw [pair_comm]

def Projected (table : Vertices → Vertices → Prop) (row : ℕ → ℕ)
    (a b : ℕ → ℕ) := ∃ P Q, table P Q ∧ keyPair row P = a ∧ keyPair row Q = b

theorem projection_obstruction (n : s.card = 5) (d : ∀ i ∈ s, (T.nbr s i).card = 2)
    (pairs : ℕ → Vertices) (row : ℕ → ℕ) (table : Vertices → Vertices → Prop)
    (allowed : ∀ i ∈ s, ∀ j ∈ s, T.adj i j → table (pairs i) (pairs j))
    (bip : ∃ c, Coloring (Projected table row) c) : False := by
  obtain ⟨c,h⟩ := bip
  exact no_five_map n d h (fun i => keyPair row (pairs i))
    (fun i m j p e => ⟨_,_,allowed i m j p e,rfl,rfl⟩)

theorem pattern_mem (G : Graph) (s C P : Vertices) :
    P ∈ (s \ C).image (G.nbr C) ↔ ∃ x ∈ s \ C, G.nbr C x = P :=
  mem_image

theorem required_patterns {allowed : Finset Vertices}
    (h : ∀ x ∈ s \ C, G.nbr C x ∈ allowed) :
    (s \ C).image (G.nbr C) ⊆ allowed ∧
    ∀ k : ℕ, (((s \ C).image (G.nbr C)).filter fun P => P.card = k).card ≤
      (allowed.filter fun P => P.card = k).card := by
  have l : (s \ C).image (G.nbr C) ⊆ allowed := by
    intro P p
    obtain ⟨x,m,rfl⟩ := mem_image.mp p
    exact h x m
  exact ⟨l,fun k => card_le_card (filter_subset_filter _ l)⟩

theorem no_bad_edge {α : Type} (R : α → α → Prop) (color : α → Bool) :
    Coloring R color ↔ ¬∃ x y, R x y ∧ color x = color y := by
  simp [Coloring]

end A404254Lean.Term25
