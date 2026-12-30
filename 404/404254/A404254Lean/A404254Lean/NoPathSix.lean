import A404254Lean.PathNeighbors

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

namespace PathSix
variable (p : G.PathSix L f)
include p

theorem excludePathSix (g : G.SixLink s x L D) : False := by
  obtain ⟨z,a⟩ := p.pathOwner g 0 (by decide)
  obtain ⟨w,b⟩ := p.pathOwner g 1 (by decide)
  obtain ⟨u,c⟩ := p.pathOwner g 2 (by decide)
  obtain ⟨v,d⟩ := p.pathOwner g 3 (by decide)
  let R : Vertices := {f 1,f 2,f 4,f 5}
  have small : R ⊆ L := by simp [R,insert_subset_iff,p.mem]
  have zu := a.ownerDiff c (p.pathNe 0 2 (by decide) (by decide) (by decide))
    (p.pathNe 0 3 (by decide) (by decide) (by decide))
  have zv := a.ownerDiff d (p.pathNe 0 3 (by decide) (by decide) (by decide))
    (p.pathNe 0 4 (by decide) (by decide) (by decide))
  have uv := c.flipped.different d (p.pathNe 2 4 (by decide) (by decide) (by decide))
  have size : R.card = 4 := by
    simp [R,p.pathNe 1 2 (by decide) (by decide) (by decide),
      p.pathNe 1 4 (by decide) (by decide) (by decide),
      p.pathNe 1 5 (by decide) (by decide) (by decide),
      p.pathNe 2 4 (by decide) (by decide) (by decide),
      p.pathNe 2 5 (by decide) (by decide) (by decide),
      p.pathNe 4 5 (by decide) (by decide) (by decide)]
  have sub : insert v (insert z (insert u R)) ⊆ s := insert_subset (g.dm d.outer).1
    (insert_subset (g.dm a.outer).1 (insert_subset (g.dm c.outer).1 (fun _ m => (g.lm (small m)).1)))
  have off : ∀ y ∈ D, y ∉ R := fun _ h m => g.outside h (small m)
  have hit := g.base.hit _ sub (by
    simp [size,zv.symm,uv.symm,zu,off _ a.outer,off _ c.outer,off _ d.outer])
  obtain ⟨r,q,m⟩ := p.pathNeighbors g a b c d
  have nz : ¬G.adj z u := p.pathNonedge g a b c
  have thin : ¬G.tri (insert z (insert u R)) := by
    apply pair_thin.mpr
    refine ⟨fun t' => g.linkThin (tri_mono small t'),?_,?_,fun e => False.elim (nz e)⟩
    · unfold R
      rw [r]
      exact indep_pair (by rw [p.adj 1 (by decide) 5 (by decide)]; decide)
    unfold R
    rw [q]
    exact indep_pair (by rw [p.adj 2 (by decide) 5 (by decide)]; decide)
  have ed := (tri_insert_iff.mp hit).resolve_left thin
  have sub' : G.nbr (insert z (insert u R)) v ⊆ {f 4,z,u} := by
    intro t h
    obtain ⟨k',e⟩ := mem_filter.mp h
    rcases mem_insert.mp k' with rfl|k'
    · simp
    rcases mem_insert.mp k' with rfl|l
    · simp
    have h' : t ∈ G.nbr R v := mem_filter.mpr ⟨l,e⟩
    unfold R at h'
    rw [m,mem_singleton] at h'
    simp [h']
  apply indep_no_edge.mp (indep_sub sub' (indep_insert (indep_pair nz) ?_)) ed
  intro t h
  have m4 : f 4 ∈ R := by simp [R]
  rw [mem_insert,mem_singleton] at h
  intro e
  have k' : f 4 ∈ G.nbr R t := mem_filter.mpr ⟨m4,G.symm e⟩
  unfold R at k'
  rcases h with rfl|rfl
  · rw [r] at k'
    simp [p.pathNe 4 1 (by decide) (by decide) (by decide),p.pathNe 4 5 (by decide) (by decide) (by decide)] at k'
  rw [q] at k'
  simp [p.pathNe 4 2 (by decide) (by decide) (by decide),p.pathNe 4 5 (by decide) (by decide) (by decide)] at k'

end PathSix

theorem Reduced.maxFive (h : G.Reduced s) : G.degreeLE s 5 := by
  intro x m
  by_contra! d
  have u := (h.local_bound m).2
  have g := h.six_link m (by omega)
  rcases g.linkShapes with ⟨f,c⟩|⟨i,j,p,e,_,_,f,c⟩|⟨f,p⟩
  · exact g.excludeSixRing c
  · exact g.excludeSquare p e c
  exact p.excludePathSix g

end A404254Lean.Graph
