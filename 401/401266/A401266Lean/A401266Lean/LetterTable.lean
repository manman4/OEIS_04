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

/-- Each unordered pair has a row in the table or is a gap.
Keep the search within the 24 orderings, without building a union of all rows. -/
set_option maxHeartbeats 12000000 in
theorem classified : ∀ p ∈ V.powersetCard 2,
    ∃ q ∈ orders, p ∈ gaps q ∨ ∃ e ∈ table q, e.1 = p := by
  decide +kernel

end A401266Lean.FourLetters
