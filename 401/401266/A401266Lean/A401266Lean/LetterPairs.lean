import A401266Lean.FourLetters

/-! Pair types in the four-letter construction. The last entry of a row
is the proposed completion. Missing pairs are recorded separately. -/

namespace A401266Lean.FourLetters
open Finset

def gaps (q : Quad) : Family :=
  let (i,j,k,l) := q
  {{edge i j,edge k l},{arr i j,i}}

def table (q : Quad) : Finset (Points × ℕ) :=
  let (i,j,k,l) := q
  {({i,j},edge i j), ({i,edge i j},j), ({i,edge j k},arr l i),
   ({edge i j,edge i k},arr l i), ({arr i j,j},edge k l),
   ({arr i j,k},arr i l), ({arr i j,edge i j},arr j i),
   ({arr i j,edge i k},arr k l), ({arr i j,edge j k},edge j l),
   ({arr i j,edge k l},j), ({arr i j,arr i k},l), ({arr i j,arr j i},edge i j),
   ({arr i j,arr k l},edge i k), ({arr i j,arr k j},arr l j),
   ({arr i j,arr j k},arr k i)}

set_option maxHeartbeats 12000000 in
theorem classified :
    orders.biUnion (fun q => gaps q ∪ (table q).image Prod.fst) = V.powersetCard 2 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem table_correct : ∀ q ∈ orders, ∀ p ∈ table q,
    p.1.card = 2 ∧ insert p.2 p.1 ∈ blocks := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem missing : ∀ p ∈ orders.biUnion gaps, ∀ t ∈ blocks, ¬ p ⊆ t := by decide +kernel

theorem unique_completion {q : Quad} (hq : q ∈ orders) {p : Points} {x : ℕ}
    (hx : (p,x) ∈ table q) {t : Points} (ht : t ∈ blocks) (hp : p ⊆ t) :
    t = insert x p := by
  obtain ⟨hc,hb⟩ := table_correct q hq (p,x) hx
  exact linear_iff_unique_pair.mp system.linear p hc _ ht _ hb hp (subset_insert _ _)

theorem table_consistent {q r : Quad} (hq : q ∈ orders) (hr : r ∈ orders)
    {p : Points} {x y : ℕ} (hx : (p,x) ∈ table q) (hy : (p,y) ∈ table r) : x = y := by
  have ht : insert y p ∈ blocks := (table_correct r hr (p,y) hy).2
  have he := unique_completion hq hx ht (subset_insert _ _)
  have hn : y ∉ p := by
    intro h
    rw [insert_eq_of_mem h] at ht
    exact (by decide : (2 : ℕ) ≠ 3)
      ((table_correct q hq (p,x) hx).1.symm.trans (system.triple _ ht))
  exact ((mem_insert.mp (show y ∈ insert x p by rw [← he]; simp)).resolve_right hn).symm

end A401266Lean.FourLetters
