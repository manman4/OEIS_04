import A404254Lean.Term25.Catalogue
import A404254Lean.Term25.PoolRun

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {G : Graph} {H : Vertices} {v lo hi : ℕ}

def SideSeed (G : Graph) (A B : Vertices) (x : ℕ) :=
  (5 ≤ (G.nbr A x).card + (G.nbr B x).card ∧ (G.nbr A x).card + (G.nbr B x).card ≤ 7) ∧
  G.alphaLE (A \ G.nbr A x) 2 ∧ (A.card = 7 → G.hasEdge (G.nbr A x))

def SidePair (G : Graph) (A : Vertices) (x y : ℕ) :=
  (G.adj x y → G.indep (G.nbr A x ∩ G.nbr A y)) ∧
  (¬G.adj x y → G.clique (G.miss A x ∩ G.miss A y))

/-- A position is a vertex of B, not its row index. Different positions
can use the same row. The order may be chosen independently of the masks.
Use a constant suffix key for unordered pools via the position ranking
or number positions in the order in which the solver visits them. -/
def SideRun (G : Graph) (H : Vertices) (v lo hi : ℕ) :=
  let A := G.nbr H v
  let B := G.miss H v
  (∀ i ∈ B, SideSeed G A B i) ∧
  ∀ (key : ℕ → ℕ) (P : Pools) (ok : Guard),
    (∀ i ∈ B, SideSeed G A B i → key i ∈ P i) →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → SidePair G A i j → ok i (key i) j (key j)) →
    ∃ xs : List ℕ, xs.length = B.card ∧ PoolRun key ok (SidePass G H v lo hi) P B xs

theorem side_run (h : Inside G H) (a : G.alphaLE H 3) (n : H.card = 14)
    (m : v ∈ H) (d : Between G H lo hi) : SideRun G H v lo hi := by
  have seed := fun i (p : i ∈ G.miss H v) => h.cross_row a n m p
  refine ⟨seed,?_⟩
  intro key P ok init pair
  obtain ⟨xs,k,w⟩ := (side_done h a m d).2 key
  refine ⟨xs,k,w.retain (fun i p => init i p (seed i p)) ?_⟩
  intro i p j q ne
  have x := (mem_filter.mp p).1
  have y := (mem_filter.mp q).1
  exact pair i p j q ne ⟨common_edge h.free (G.nbr_subset ..) x y,
    fun e => inside_missing a x (mem_filter.mpr ⟨y,ne.symm,e⟩) (G.nbr_subset ..)⟩

theorem restore_used {B A : Vertices} {x z : ℕ} (o : x ∉ B) :
    used (G.nbr A) (insert x B) z - (if z ∈ G.nbr A x then 1 else 0) =
      used (G.nbr A) B z := by
  rw [used_step o,Nat.add_sub_cancel]

end A404254Lean.Term25
