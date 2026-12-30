import A404254Lean.Unlinked

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

theorem sees_pair (G : Graph) (x z i : ℕ) :
    G.indep (G.nbr {z,i} x) ↔ ¬(G.adj x z ∧ G.adj x i ∧ G.adj z i) := by
  have a : ¬G.hasEdge (G.nbr {i} x) := indep_no_edge.mp
    (indep_sub (G.nbr_subset _ x) (G.indep_single i))
  by_cases b : G.adj x z
  · have q : G.nbr {z,i} x = insert z (G.nbr {i} x) := by simp [nbr,filter_insert,b]
    rw [q,indep_no_edge,edge_insert_iff]
    have e : (G.nbr (G.nbr {i} x) z).Nonempty ↔ G.adj x i ∧ G.adj z i := by
      simp [Finset.Nonempty,nbr]
    rw [e]
    tauto
  · have q : G.nbr {z,i} x = G.nbr {i} x := by simp [nbr,filter_insert,b]
    simp [q,indep_no_edge,a,b]

noncomputable def tailPool (G : Graph) (s M : Vertices) (x y z : ℕ) :=
  (G.pool s x y).filter (fun i => (i ∈ M → z < i) ∧
    ¬(G.adj z i ∧ ((G.adj x z ∧ G.adj x i) ∨ (G.adj y z ∧ G.adj y i))))

def earlierTest (G : Graph) (s M : Vertices) (x y z : ℕ) :=
  (G.unlinked x y).canExtend 4 {x,y,z} (G.tailPool s M x y z)

theorem thin_four (hz : z ∈ G.pool s x y) {i : ℕ} (hi : i ∈ G.pool s x y) :
    ¬G.tri (insert x (insert y {z,i})) ↔
      ¬(G.adj z i ∧ ((G.adj x z ∧ G.adj x i) ∨ (G.adj y z ∧ G.adj y i))) := by
  have a : ¬G.tri {z,i} := by
    intro t
    have := tri_size t
    have := card_insert_le z ({i} : Vertices)
    rw [card_singleton] at this
    omega
  have b : G.adj x y → ¬(G.nbr {z,i} x ∩ G.nbr {z,i} y).Nonempty := by
    rintro l ⟨j,hj⟩
    obtain ⟨p,q⟩ := mem_inter.mp hj
    have m : j ∈ G.pool s x y := (insert_subset hz (singleton_subset_iff.mpr hi)) (mem_filter.mp p).1
    exact (mem_filter.mp m).2 ⟨l,(mem_filter.mp p).2,(mem_filter.mp q).2⟩
  rw [pair_thin,sees_pair,sees_pair]
  tauto

theorem seed_valid (hx : x ∉ s) (hy : y ∉ s) (hz : z ∈ G.pool s x y) (m : z ∈ M) :
    (G.unlinked x y).poolValid {x,y,z} (G.tailPool s M x y z) := by
  have zn := (mem_filter.mp hz).1
  have a := (unlinked_thin (G:=G) hx hy (insert_subset zn (singleton_subset_iff.mpr zn))).mp
    ((thin_four hz hz).mpr (fun h => G.loop _ h.1))
  refine ⟨by simpa using a.2,?_⟩
  intro i hi
  obtain ⟨q,l,b⟩ := mem_filter.mp hi
  have j := (mem_filter.mp q).1
  have ix : i ≠ x := fun e => hx (e ▸ j)
  have iy : i ≠ y := fun e => hy (e ▸ j)
  have iz : i ≠ z := fun e => (l (e.symm ▸ m)).ne e.symm
  refine ⟨by simp [ix,iy,iz],?_⟩
  have d := (unlinked_thin (G:=G) hx hy (insert_subset zn (singleton_subset_iff.mpr j))).mp
    ((thin_four hz q).mpr b)
  rw [insert_comm i x,insert_comm i y,show ({i,z} : Vertices) = {z,i} by ext; simp [or_comm]]
  exact d.2

end A404254Lean.Graph
