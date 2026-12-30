import A404254Lean.TrimTriangles
import A404254Lean.PairTests

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

structure SixLink (G : Graph) (s : Vertices) (x : ℕ) (L D : Vertices) : Prop where
  base : G.Reduced s
  center : x ∈ s
  left : L = G.nbr s x
  right : D = G.miss s x
  six : L.card = 6

theorem Reduced.six_link (g : G.Reduced s) (m : x ∈ s) (c : (G.nbr s x).card = 6) :
    G.SixLink s x (G.nbr s x) (G.miss s x) := ⟨g,m,rfl,rfl,c⟩

namespace SixLink
variable (g : G.SixLink s x L D)
include g

theorem five : D.card = 5 := by
  have e := G.card_nbr_add_miss g.center
  rw [← g.left,← g.right,g.six,g.base.size] at e
  omega

theorem linkThin : ¬G.tri L := g.left.symm ▸ (g.base.local_bound g.center).1

theorem lm (h : i ∈ L) : i ∈ s ∧ G.adj x i := mem_filter.mp (show i ∈ G.nbr s x from g.left ▸ h)

theorem dm (h : z ∈ D) : z ∈ s ∧ z ≠ x ∧ ¬G.adj x z := mem_filter.mp (show z ∈ G.miss s x from g.right ▸ h)

theorem outside (h : z ∈ D) : z ∉ L := fun q => (g.dm h).2.2 (g.lm q).2

theorem linkDegree (m : i ∈ L) :
    1 ≤ (G.nbr L i).card ∧ (G.nbr L i).card ≤ 2 := by
  rw [g.left,common_nbr]
  exact g.base.book g.center (g.lm m).1 (g.lm m).2

theorem hasDuty (h : z ∈ D) : G.hasEdge (G.nbr L z) := by
  have sub : insert z L ⊆ s := insert_subset (g.dm h).1 (fun _ m => (g.lm m).1)
  have a := g.base.hit _ sub (by rw [card_insert_of_notMem (g.outside h),g.six])
  exact (tri_insert_iff.mp a).resolve_left g.linkThin

theorem dutyUnique (m : i ∈ L) (n : j ∈ L) (ij : G.adj i j)
    (a : z ∈ D) (b : w ∈ D) (zi : G.adj z i) (zj : G.adj z j)
    (wi : G.adj w i) (wj : G.adj w j) : z = w := by
  obtain ⟨is',xi⟩ := g.lm m
  obtain ⟨js,xj⟩ := g.lm n
  have h : ({z,w,x} : Vertices) ⊆ G.nbr s i ∩ G.nbr s j := by
    simp [insert_subset_iff,nbr,(g.dm a).1,(g.dm b).1,g.center,
      G.symm xi,G.symm xj,G.symm zi,G.symm zj,G.symm wi,G.symm wj]
  have lim := le_trans (card_le_card h) (g.base.book is' js ij).2
  by_contra zw
  rw [triple_card zw (g.dm a).2.1 (g.dm b).2.1] at lim
  omega

end SixLink
end A404254Lean.Graph
