import A404254Lean.Term25.FixedScan
import A404254Lean.Term25.CliqueRows

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

open Mask
variable {G : Graph} {s C Q A U X Y : Vertices} {v x n : ℕ}

def Scanned (G : Graph) (H C : Vertices) (x : ℕ) :=
  Tested (C.filter fun y => ¬MayMiss G H x y) (G.nbr C x)
    (C.filter fun y => MayJoin G H x y) ∧ G.nbr C x ≠ C

theorem scan_fifth (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (l : x ∈ G.miss s v \ C) (p : C ⊆ G.miss s v) (k : C.card = 4) (i : G.clique C) :
    Scanned G (G.nbr s v) C x := by
  obtain ⟨u,t,d⟩ := links_between b a m l p k i
  exact ⟨test_loop u t,d⟩

end A404254Lean.Term25
