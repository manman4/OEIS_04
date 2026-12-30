import A404254Lean.Support

/-! A neighbour of a point outside all triangles cannot meet two
vertices of the same triangle in the opposite part. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s r : Vertices} {v l m x y z : ℕ}

theorem six_obstruction (a : G.compl.adj v l) (b : G.compl.adj v m)
    (c : G.compl.adj l x) (d : G.compl.adj l y) (e : G.compl.adj m z)
    (f : G.compl.adj x y) (g : G.compl.adj x z) (h : G.compl.adj y z) :
    ¬G.tri {v,l,m,x,y,z} := by
  rintro ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩
  simp only [mem_insert,mem_singleton] at hi hj hk
  have := ne ij
  have := ne ik
  have := ne jk
  have := G.symm ij
  have := G.symm ik
  have := G.symm jk
  have := a.2
  have := b.2
  have := c.2
  have := d.2
  have := e.2
  have := f.2
  have := g.2
  have := h.2
  grind

theorem misses_link (hx : x ∈ T.miss s v) (hl : l ∈ T.nbr s v) : l ≠ x := by
  rintro rfl
  exact (mem_filter.mp hx).2.2 (mem_filter.mp hl).2

theorem link_thin (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (hv : v ∈ s) (i : G.compl.indep (G.compl.nbr s v))
    (k : G.compl.block s r) (sub : r ⊆ G.compl.miss s v) (hl : l ∈ G.compl.nbr s v)
    (hx : x ∈ r) (hy : y ∈ r) (xy : x ≠ y) (lx : G.compl.adj l x)
    (ly : G.compl.adj l y) : False := by
  obtain ⟨z,hz,zx,zy,eq⟩ := third_exists k hx hy xy
  have lout : l ∉ r := fun e => misses_link (sub e) hl rfl
  have lz : ¬G.compl.adj l z := by
    intro lz
    apply adjacent_not_all (fourteen_no_four hf h n.ge) k (nbr_subset _ _ _ hl) lout
    rw [eq]
    simp [lx,ly,lz]
  obtain ⟨m,hm,zm⟩ := (outside_triangle hf h n hv i).2.2.2.2 z (sub hz)
  have lm : l ≠ m := by rintro rfl; exact lz (G.compl.symm zm)
  obtain ⟨ls,vl⟩ := mem_filter.mp hl
  obtain ⟨ms,vm⟩ := mem_filter.mp hm
  have vx := (mem_filter.mp (sub hx)).2.1.symm
  have vy := (mem_filter.mp (sub hy)).2.1.symm
  have vz := (mem_filter.mp (sub hz)).2.1.symm
  have hc : ({v,l,m,x,y,z} : Vertices).card = 6 := by
    simp [ne vl,ne vm,vx,vy,vz,lm,ne lx,ne ly,misses_link (sub hz) hl,
      misses_link (sub hx) hm,misses_link (sub hy) hm,(ne zm).symm,xy,zx.symm,zy.symm]
  exact six_obstruction vl vm lx ly (G.compl.symm zm) (k.2.2 hx hy xy)
    (k.2.2 hx hz zx.symm) (k.2.2 hy hz zy.symm)
    (h _ (by simp [insert_subset_iff,hv,ls,ms,k.1 hx,k.1 hy,k.1 hz]) hc)

theorem force_third (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (hv : v ∈ s) (i : G.compl.indep (G.compl.nbr s v))
    (k : G.compl.block s r) (sub : r ⊆ G.compl.miss s v)
    (hx : x ∈ r) (hy : y ∈ r) (xy : x ≠ y) (hz : z ∈ s)
    (zx : G.compl.adj z x) (zy : G.compl.adj z y) : z ∈ G.compl.miss s v := by
  apply mem_filter.mpr
  refine ⟨hz,?_,?_⟩
  · rintro rfl; exact (mem_filter.mp (sub hx)).2.2 zx
  · intro e
    exact link_thin hf h n hv i k sub (mem_filter.mpr ⟨hz,e⟩) hx hy xy zx zy

end A404254Lean.Graph
