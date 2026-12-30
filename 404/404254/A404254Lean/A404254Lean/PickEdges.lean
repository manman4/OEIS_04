import A404254Lean.LinkShapes

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

/-- The indexed list covers all undirected edges. -/
structure EdgeList (G : Graph) (L : Vertices) (n : ℕ) (a b : ℕ → ℕ) : Prop where
  edge : ∀ r < n, a r ∈ L ∧ b r ∈ L ∧ G.adj (a r) (b r)
  covers : ∀ {u v}, u ∈ L → v ∈ L → G.adj u v →
    ∃ r < n, (u = a r ∧ v = b r) ∨ (v = a r ∧ u = b r)

variable {a b : ℕ → ℕ} {n : ℕ}

/-- Pick one edge per outside vertex. The result is injective. -/
structure Picks (G : Graph) (D : Vertices) (n : ℕ) (a b d : ℕ → ℕ) : Prop where
  sees : ∀ z ∈ D, d z < n ∧ G.adj z (a (d z)) ∧ G.adj z (b (d z))
  inj : Set.InjOn d D

theorem SixLink.pickEdges (g : G.SixLink s x L D) (c : G.EdgeList L n a b) :
    ∃ d, G.Picks D n a b d := by
  have pick : ∀ z, ∃ r, z ∈ D → r < n ∧ G.adj z (a r) ∧ G.adj z (b r) := by
    intro z
    by_cases m : z ∈ D
    · obtain ⟨i,h,j,q,e⟩ := g.hasDuty m
      obtain ⟨il,zi⟩ := mem_filter.mp h
      obtain ⟨jl,zj⟩ := mem_filter.mp q
      obtain ⟨r,u,o⟩ := c.covers il jl e
      refine ⟨r,fun _ => ⟨u,?_⟩⟩
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨zi,zj⟩
      · exact ⟨zj,zi⟩
    exact ⟨0,fun q => False.elim (m q)⟩
  let d := fun z => Classical.choose (pick z)
  have sees : ∀ z ∈ D, d z < n ∧ G.adj z (a (d z)) ∧ G.adj z (b (d z)) :=
    fun z m => Classical.choose_spec (pick z) m
  refine ⟨d,sees,?_⟩
  intro z m w q eq
  obtain ⟨r,h,f⟩ := sees z m
  obtain ⟨il,jl,e⟩ := c.edge _ r
  rw [eq] at h f il jl e
  exact g.dutyUnique il jl e m q h f (sees w q).2.1 (sees w q).2.2

variable {d : ℕ → ℕ}

theorem SixLink.indexUnique (g : G.SixLink s x L D) (c : G.EdgeList L n a b)
    (p : G.Picks D n a b d) {r : ℕ} (m : z ∈ D) (u' : G.adj z (a r))
    (v' : G.adj z (b r)) (q : r ∈ D.image d) : d z = r := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp q
  obtain ⟨l,wa,wb⟩ := p.sees _ h
  obtain ⟨al,bl,e⟩ := c.edge _ l
  exact congrArg d (g.dutyUnique al bl e m h u' v' wa wb)

theorem SixLink.oneSpare (g : G.SixLink s x L D) (p : G.Picks D 6 a b d) :
    ∃ r < 6, ∀ k < 6, k ≠ r → k ∈ D.image d := by
  have sub : D.image d ⊆ range 6 := image_subset_iff.mpr fun _ h => mem_range.mpr (p.sees _ h).1
  have sz := card_sdiff_of_subset sub
  rw [card_range,card_image_of_injOn p.inj,g.five] at sz
  obtain ⟨r,eq⟩ := card_eq_one.mp sz
  have h : r ∈ range 6 \ D.image d := by simp [eq]
  refine ⟨r,mem_range.mp (mem_sdiff.mp h).1,?_⟩
  intro k q t
  by_contra v'
  have z' : k ∈ range 6 \ D.image d := mem_sdiff.mpr ⟨mem_range.mpr q,v'⟩
  exact t (mem_singleton.mp (eq ▸ z'))

theorem SixLink.soleExcept (g : G.SixLink s x L D) (c : G.EdgeList L n a b)
    (p : G.Picks D n a b d) {r : ℕ} (e : ∀ k < n, k ≠ r → k ∈ D.image d)
    (h : z ∈ D) (off : ¬(G.adj z (a r) ∧ G.adj z (b r))) :
    G.Sole L D z (a (d z)) (b (d z)) := by
  obtain ⟨l,y,q⟩ := p.sees _ h
  obtain ⟨m,t',j'⟩ := c.edge _ l
  refine ⟨h,m,t',j',y,q,?_⟩
  intro i j il jl ij zi zj
  obtain ⟨k,bk,u⟩ := c.covers il jl ij
  have both : G.adj z (a k) ∧ G.adj z (b k) := by
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨zi,zj⟩
    · exact ⟨zj,zi⟩
  have eq := g.indexUnique c p h both.1 both.2 (e k bk (fun f => off (f ▸ both)))
  rw [eq]
  exact u.imp And.left And.right

end A404254Lean.Graph
