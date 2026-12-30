import A404254Lean.Build17

/-! Local identities on the twelve labels of the icosahedron. -/
namespace A404254Lean.Seventeen
open Finset Graph

def opposite (i : ℕ) : ℕ := if i < 5 then i+5 else if i < 10 then i-5 else 21-i
def shift (i : ℕ) : ℕ := if i < 5 then (i+1)%5 else if i < 10 then 5+(i+1)%5 else i
def ring5 (i : ℕ) := base.filter fun j => ico i j = true

set_option maxHeartbeats 1600000 in
theorem symmetries : ∀ i j : Fin 12,
    shift i < 12 ∧ opposite i < 12 ∧ opposite (opposite i) = i.val ∧
    (shift i = shift j ↔ i = j) ∧
    ico (shift i) (shift j) = ico i j ∧ ico (opposite i) (opposite j) = ico i j := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem wheel_table : ∀ i j : Fin 12,
    (ring5 i).card = 5 ∧ opposite i ≠ i.val ∧
    (j.val ≠ i.val ∧ ico i j ≠ true ↔ j.val = opposite i ∨ ico (opposite i) j = true) ∧
    ico i (opposite i) = false ∧
    (ico i j = true → ((ring5 i).filter (fun k => ico j k = true)).card = 2) := by
  decide +kernel

open scoped Classical
variable {x y : ℕ}
theorem ring_eq (x : ℕ) : I.nbr base x = ring5 x := by
  ext y
  simp [nbr,ring5,I]

theorem regular_ico (x : ℕ) (hx : x ∈ base) : (I.nbr base x).card = 5 := by
  let i : Fin 12 := ⟨x,mem_range.mp hx⟩
  rw [ring_eq]
  exact (wheel_table i i).1

theorem regular_ring (hx : x ∈ base) (hy : y ∈ I.nbr base x) :
    (I.nbr (I.nbr base x) y).card = 2 := by
  let i : Fin 12 := ⟨x,mem_range.mp hx⟩
  let j : Fin 12 := ⟨y,mem_range.mp (mem_filter.mp hy).1⟩
  have e := (wheel_table i j).2.2.2.2 (mem_filter.mp hy).2
  have eq : I.nbr (I.nbr base x) y = (ring5 x).filter (fun k => ico y k = true) := by
    rw [ring_eq]; ext k; simp [nbr,I]
  rw [eq]
  exact e

theorem anti_mem (hx : x ∈ base) : opposite x ∈ base := by
  let i : Fin 12 := ⟨x,mem_range.mp hx⟩
  exact mem_range.mpr (symmetries i i).2.1

theorem anti_not_adj (hx : x ∈ base) : ¬I.adj x (opposite x) := by
  let i : Fin 12 := ⟨x,mem_range.mp hx⟩
  exact fun h => Bool.false_ne_true ((wheel_table i i).2.2.2.1.symm.trans h)

theorem wheel (hx : x ∈ base) :
    I.miss base x = insert (opposite x) (I.nbr base (opposite x)) := by
  ext y
  by_cases hy : y ∈ base
  · simp only [miss,nbr,mem_filter,mem_insert,hy,true_and]
    exact (wheel_table ⟨x,mem_range.mp hx⟩ ⟨y,mem_range.mp hy⟩).2.2.1
  · have e : y ≠ opposite x := by rintro rfl; exact hy (anti_mem hx)
    simp [miss,nbr,hy,e]

theorem anti_no_common (hx : x ∈ base) (hy : y ∈ base)
    (e : I.adj x y) : ¬I.adj (opposite x) y := by
  intro f
  have m : y ∈ I.miss base x := by
    rw [wheel hx]
    exact mem_insert_of_mem (mem_filter.mpr ⟨hy,f⟩)
  exact (mem_filter.mp m).2.2 e

end A404254Lean.Seventeen
