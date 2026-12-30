import A404254Lean.Build21

/-! Local facts used to exclude cliques. The checks below concern
neighbourhoods of individual vertices and pairs of vertices. -/
namespace A404254Lean.TwentyOne
open Finset Graph

def link (s : Vertices) (x : ℕ) := s.filter fun y => edge x y = true
def coveredPair (s : Vertices) (a b : ℕ) := link (link s a) b
def thinLink (s : Vertices) : Prop := ∀ x ∈ s, ∀ y ∈ link s x, coveredPair s x y = ∅

theorem row_data : ∀ i : Fin 7,
    (A.filter (fun j => i.val ≠ j ∧ edge i j ≠ true)).card = 2 ∧
    (C.filter (fun j => 14+i.val ≠ j ∧ edge (14+i.val) j ≠ true)).card = 2 ∧
    (link C i).card = 3 ∧ (link A (14+i.val)).card = 3 ∧
    thinLink (link C i) ∧ thinLink (link A (14+i.val)) := by
  unfold thinLink
  decide +kernel

theorem zero_links :
    link C 0 = {14,15,17} ∧ link A 14 = {0,4,6} ∧
    link A 7 = {0,3,4,5,6} ∧ link C 7 = {15,17,18,19,20} := by
  decide +kernel

theorem difference_table : ∀ i : Fin 7, i.val ≠ 0 →
    (({0,1,3} : Vertices).filter fun a => (a+i.val)%7 ∈ ({0,1,3} : Vertices)).card = 1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem pair_data : ∀ i j : Fin 7,
    (i ≠ j → (coveredPair C i j).card = 1) ∧
    (edge (7+i.val) (7+j.val) = true → thinLink (coveredPair AC (7+i.val) (7+j.val))) ∧
    (edge (7+i.val) (7+j.val) = true → coveredPair B (7+i.val) (7+j.val) = ∅) := by
  unfold thinLink
  decide +kernel

theorem zero_three :
    coveredPair AC 7 10 = {0,3,6,15,18,20} ∧
    (∀ i ∈ coveredPair AC 7 10, ∀ j ∈ coveredPair AC 7 10,
      (i < 7 ↔ j < 7) → (edge i j = true ↔ (i=0 ∧ j=6) ∨ (i=6 ∧ j=0) ∨ (i=15 ∧ j=18) ∨ (i=18 ∧ j=15))) ∧
    coveredPair C 0 6 = {14} ∧ coveredPair A 15 18 = {1} := by
  decide +kernel

theorem row_witness : G.clique {0,1,2} ∧ G.clique {14,15,18} := by
  have cl {x y z : ℕ} (a : edge x y = true) (b : edge x z = true) (c : edge y z = true) :
      G.clique {x,y,z} := by
    intro i hi j hj ij
    change G.adj x y at a
    change G.adj x z at b
    change G.adj y z at c
    simp only [mem_insert,mem_singleton] at hi hj
    have := G.symm a
    have := G.symm b
    have := G.symm c
    grind
  exact ⟨cl (by decide) (by decide) (by decide),cl (by decide) (by decide) (by decide)⟩

open scoped Classical

theorem link_eq (s : Vertices) (x : ℕ) : link s x = G.nbr s x := by
  ext j; simp [link,nbr,G]

theorem thin_no_tri {s : Vertices} (h : thinLink s) : ¬G.tri s := by
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
  have i : c ∈ coveredPair s a b := mem_filter.mpr ⟨mem_filter.mpr ⟨hc,ac⟩,bc⟩
  rw [h a ha b (mem_filter.mpr ⟨hb,ab⟩)] at i
  exact notMem_empty _ i

theorem off_row {x : ℕ} (hx : x ∈ A) : ¬G.tri (G.nbr C x) := by
  rw [← link_eq]
  exact thin_no_tri (row_data ⟨x,mem_range.mp hx⟩).2.2.2.2.1

theorem c_index {x : ℕ} (hx : x ∈ C) : ∃ i : Fin 7, x = 14+i.val := by
  obtain ⟨l,r⟩ := (rows x).2.2.mp hx
  exact ⟨⟨x-14,by omega⟩,by dsimp; omega⟩

theorem b_index {x : ℕ} (hx : x ∈ B) : ∃ i : Fin 7, x = 7+i.val := by
  obtain ⟨l,r⟩ := (rows x).2.1.mp hx
  exact ⟨⟨x-7,by omega⟩,by dsimp; omega⟩

theorem off_row' {x : ℕ} (hx : x ∈ C) : ¬G.tri (G.nbr A x) := by
  obtain ⟨i,rfl⟩ := c_index hx
  rw [← link_eq]
  exact thin_no_tri (row_data i).2.2.2.2.2

end A404254Lean.TwentyOne
