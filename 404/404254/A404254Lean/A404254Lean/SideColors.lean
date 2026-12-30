import A404254Lean.ReflectSeven
import A404254Lean.PageEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b i j v : ℕ}

def uniqueColor (G : Graph) (I : Vertices) (v : ℕ) : Prop :=
  ∃! i, i ∈ I ∧ G.adj i v

theorem uniqueColor.equal (h : G.uniqueColor I v)
    (r : i ∈ I) (e : G.adj i v) (t : j ∈ I) (f : G.adj j v) : i = j :=
  ExistsUnique.unique h ⟨r,e⟩ ⟨t,f⟩

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem outerHits (l : G.indep (G.nbr O a)) (r : G.indep (G.nbr O b)) : G.hits O 5 := by
  intro t sub c
  exact p.outerFive sub c (indep_sub (filter_subset_filter _ sub) l)
    (indep_sub (filter_subset_filter _ sub) r)

theorem sideOrder (l : G.indep (G.nbr O a)) (r : G.indep (G.nbr O b)) :
    ∃ x, G.compl.CycleOrder O 6 x ∧ G.nbr O a = {x 0,x 1} ∧
      (G.nbr O b = {x 2,x 3} ∨ G.nbr O b = {x 3,x 4}) :=
  normalized_edges (seven_complement (free_sub p.offGraph p.g.free) (p.outerHits l r) p.outerSize)
    p.outerSize (nbr_subset ..) (nbr_subset ..) p.sideSize p.swapEnds.sideSize l r p.sidesApart

theorem sideUnique (h : G.hits O 5) (m : v ∈ G.nbr O a) : G.uniqueColor I v := by
  obtain ⟨vo,av⟩ := mem_filter.mp m
  have vs := p.offGraph vo
  have out := disjoint_left.mp p.separate vo
  obtain ⟨i,t,e⟩ := p.g.dominates p.inGraph p.pageInd p.count vs out
  refine ⟨i,⟨t,G.symm e⟩,?_⟩
  rintro j ⟨u,f⟩
  by_contra q
  have sub : ({a,j,i} : Vertices) ⊆ G.nbr (s \ O) v := by
    have w : i ∉ O := fun y => disjoint_left.mp p.separate y t
    have z : j ∉ O := fun y => disjoint_left.mp p.separate y u
    simp [insert_subset_iff,nbr,p.ha,p.offOuter,p.inGraph t,p.inGraph u,e,G.symm f,G.symm av,w,z]
  have c := card_le_card sub
  rw [triple_card (fun y : a = j => p.offPage (y.symm ▸ u)) (fun y : a = i => p.offPage (y.symm ▸ t)) q] at c
  have d := p5_regular (free_sub p.offGraph p.g.free) h p.outerSize.ge vo
  have := deg_split p.offGraph G v
  have := (nbr_small vs p.g.free p.g.hit).2
  omega

theorem gapColor {u w : ℕ} (hu : u ∈ O) (hv : v ∈ O) (hw : w ∈ O)
    (off : Disjoint ({u,v,w} : Vertices) (G.nbr O b))
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (e : ¬G.adj u v) (f : ¬G.adj v w) :
    ∃ i ∈ I, G.adj i u ∧ G.adj i w := by
  have thin : ¬G.tri {u,v,w} := by
    rw [tri_insert_iff]
    have t : ¬G.tri {v,w} := fun y => by have := tri_size y; simp [vw] at this
    exact not_or.mpr ⟨t,indep_no_edge.mp (indep_sub (nbr_subset ..) (indep_pair f))⟩
  have sub : ({u,v,w} : Vertices) ⊆ O := by simp [insert_subset_iff,hu,hv,hw]
  obtain ⟨i,m⟩ := card_pos.mp ((p.threeFour sub off thin).1 (triple_card uv uw vw))
  obtain ⟨hi,x,r,y,t,xy⟩ := mem_filter.mp m
  obtain ⟨hx,ix⟩ := mem_filter.mp r
  obtain ⟨hy,iy⟩ := mem_filter.mp t
  simp only [mem_insert,mem_singleton] at hx hy
  refine ⟨i,hi,?_⟩
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first | exact ⟨ix,iy⟩ | exact ⟨iy,ix⟩ | exact False.elim (ne xy rfl) |
    exact False.elim (e xy) | exact False.elim (f xy) |
    exact False.elim (e (G.symm xy)) | exact False.elim (f (G.symm xy))

end Pages
end A404254Lean.Graph
