import A404254Lean.AllPentagons

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}

variable {y : ℕ}
namespace CycleOrder
variable (c : G.CycleOrder L 4 a)
include c

theorem fiveSize : L.card = 5 := by
  rw [← c.allV,card_image_of_injOn,card_range]
  intro i m j n
  exact c.inj _ (Nat.le_of_lt_succ (mem_range.mp m)) _ (Nat.le_of_lt_succ (mem_range.mp n))

theorem fiveIndex (h : x ∈ L) : ∃ r ≤ 4, x = a r := by
  rw [← c.allV] at h
  obtain ⟨r,m,rfl⟩ := mem_image.mp h
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp m),rfl⟩

theorem fivePath (h : x ∈ L) (m : y ∈ L) (n : z ∈ L) (u' : u ∈ L) (v' : v ∈ L)
    (xy : G.adj x y) (yz : G.adj y z) (zu : G.adj z u) (uv : G.adj u v)
    (xz : x ≠ z) (yu : y ≠ u) (zv : z ≠ v) : G.adj x v := by
  obtain ⟨i,hi,rfl⟩ := c.fiveIndex h
  obtain ⟨j,hj,rfl⟩ := c.fiveIndex m
  obtain ⟨k,hk,rfl⟩ := c.fiveIndex n
  obtain ⟨l,hl,rfl⟩ := c.fiveIndex u'
  obtain ⟨r,hr,rfl⟩ := c.fiveIndex v'
  have ik : i ≠ k := fun e => xz (congrArg a e)
  have jl : j ≠ l := fun e => yu (congrArg a e)
  have kr : k ≠ r := fun e => zv (congrArg a e)
  rw [c.adj _ hi _ hj] at xy
  rw [c.adj _ hj _ hk] at yz
  rw [c.adj _ hk _ hl] at zu
  rw [c.adj _ hl _ hr] at uv
  rw [c.adj _ hi _ hr]
  omega

theorem fiveTwo (m : x ∈ L) : 2 ≤ (G.nbr L x).card := by
  obtain ⟨i,h,rfl⟩ := c.fiveIndex m
  have u : (i+1)%5 ≤ 4 := by omega
  have v : (i+4)%5 ≤ 4 := by omega
  have d : a ((i+1)%5) ≠ a ((i+4)%5) := fun e => by
    have := c.inj _ u _ v e
    omega
  have r : a ((i+1)%5) ∈ G.nbr L (a i) :=
    mem_filter.mpr ⟨c.mem _ u,(c.adj _ h _ u).mpr (by omega)⟩
  have t : a ((i+4)%5) ∈ G.nbr L (a i) :=
    mem_filter.mpr ⟨c.mem _ v,(c.adj _ h _ v).mpr (by omega)⟩
  simpa [d] using card_le_card (insert_subset r (singleton_subset_iff.mpr t))

end CycleOrder

theorem Reduced.regFive (g : G.Reduced s) (h : x ∈ s) : (G.nbr s x).card = 5 := by
  obtain ⟨f,c⟩ := g.allPentagons h
  exact c.fiveSize

theorem Reduced.twoFaces (g : G.Reduced s) (h : x ∈ s) (m : y ∈ s) (e : G.adj x y) :
    (G.nbr s x ∩ G.nbr s y).card = 2 := by
  obtain ⟨f,c⟩ := g.allPentagons h
  have t := c.fiveTwo (mem_filter.mpr ⟨m,e⟩)
  rw [common_nbr] at t
  exact le_antisymm (g.book h m e).2 t

end A404254Lean.Graph
