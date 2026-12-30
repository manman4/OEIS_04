import A404254Lean.SixLink

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

/-- The only edge of L seen in full by z has endpoints i,j. -/
structure Sole (G : Graph) (L D : Vertices) (z i j : ℕ) : Prop where
  outer : z ∈ D
  first : i ∈ L
  second : j ∈ L
  edge : G.adj i j
  one : G.adj z i
  two : G.adj z j
  only : ∀ {u v}, u ∈ L → v ∈ L → G.adj u v → G.adj z u → G.adj z v → u = i ∨ u = j

theorem Sole.flipped (a : G.Sole L D z i j) : G.Sole L D z j i :=
  ⟨a.outer,a.second,a.first,G.symm a.edge,a.two,a.one,fun m n e r f => (a.only m n e r f).symm⟩

theorem Sole.eraseFirst (a : G.Sole L D z i j) :
    ¬G.hasEdge (G.nbr (L.erase i) z) := by
  rintro ⟨u',m,v',n,e⟩
  obtain ⟨h,r⟩ := mem_filter.mp m
  obtain ⟨q,f⟩ := mem_filter.mp n
  obtain ⟨ui,ul⟩ := mem_erase.mp h
  obtain ⟨vi,vl⟩ := mem_erase.mp q
  exact ne e (((a.only ul vl e r f).resolve_left ui).trans
    ((a.only vl ul (G.symm e) f r).resolve_left vi).symm)

theorem Sole.avoid (a : G.Sole L D z i j) (m : t ∈ L) (zt : G.adj z t)
    (ti : t ≠ i) (tj : t ≠ j) : ¬G.adj t i ∧ ¬G.adj t j := by
  have no : ¬(t = i ∨ t = j) := not_or.mpr ⟨ti,tj⟩
  exact ⟨fun e => no (a.only m a.first e zt a.one),fun e => no (a.only m a.second e zt a.two)⟩

theorem Sole.different (a : G.Sole L D z i j) (b : G.Sole L D w i k) (jk : j ≠ k) :
    z ≠ w := by
  rintro rfl
  exact jk ((a.only b.second b.first (G.symm b.edge) b.two b.one).resolve_left
    (ne b.edge).symm).symm

end A404254Lean.Graph
