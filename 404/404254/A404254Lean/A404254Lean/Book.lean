import A404254Lean.PairTests
import A404254Lean.TriangleCount
import A404254Lean.Volumes

/-! Three triangles on an edge in the twelve-vertex graph of Appendix A. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I : Vertices} {a b : ℕ}

structure Twelve (G : Graph) (s : Vertices) : Prop where
  size : s.card = 12
  free : G.free s 4
  alpha : G.alphaLE s 3
  hit : G.hits s 7

theorem Twelve.three_neighbors (g : G.Twelve s) (ha : a ∈ s) (hb : b ∈ s)
    (ab : G.adj a b) (m : 3 ≤ (G.nbr s a ∩ G.nbr s b).card) :
    G.indep (G.nbr s a ∩ G.nbr s b) ∧ (G.nbr s a ∩ G.nbr s b).card = 3 := by
  have i := indep_nbr (nbr_small ha g.free g.hit).1 (mem_filter.mpr ⟨hb,ab⟩)
  rw [common_nbr] at i
  exact ⟨i,le_antisymm (g.alpha _ (Subset.trans inter_subset_left (nbr_subset ..)) i) m⟩

theorem Twelve.dominates (g : G.Twelve s) (sub : I ⊆ s) (i : G.indep I) (size : I.card = 3)
    {x : ℕ} (hx : x ∈ s) (out : x ∉ I) : ∃ y ∈ I, G.adj x y := by
  by_contra! h
  have u := g.alpha _ (insert_subset hx sub) (indep_insert i h)
  rw [card_insert_of_notMem out,size] at u
  omega

/-- Keep the common neighbors and the non-neighbors of the first endpoint.
If its degree is at most five there are at least nine vertices left. The
order bound forces exactly nine, so a third deleted vertex exists. -/
theorem Twelve.endpoint (g : G.Twelve s) (ha : a ∈ s) (hb : b ∈ s)
    (ab : G.adj a b) (eq : I = G.nbr s a ∩ G.nbr s b) (size : I.card = 3)
    (ind : G.indep I) : (G.nbr s a).card = 6 := by
  have upper := (nbr_small ha g.free g.hit).2
  by_contra bad
  have ss : I ⊆ s := eq ▸ Subset.trans inter_subset_left (nbr_subset ..)
  let w := G.miss s a ∪ I
  have sub : w ⊆ s := union_subset (miss_subset ..) ss
  have dis : Disjoint (G.miss s a) I := by
    rw [eq]
    exact disjoint_left.mpr fun _ x y => (mem_filter.mp x).2.2
      (mem_filter.mp (mem_inter.mp y).1).2
  have aw : a ∉ w := by
    intro p
    rcases mem_union.mp p with r|r
    · exact (mem_filter.mp r).2.1 rfl
    rw [eq] at r
    exact nbr_excludes G s a (mem_inter.mp r).1
  have bw : b ∉ w := by
    intro p
    rcases mem_union.mp p with r|r
    · exact (mem_filter.mp r).2.2 ab
    rw [eq] at r
    exact nbr_excludes G s b (mem_inter.mp r).2
  have p : G.hits w 6 := by
    apply covered ha g.hit sub aw
    apply indep_sub _ ind
    intro z hz
    obtain ⟨r,e⟩ := mem_filter.mp hz
    exact (mem_union.mp r).resolve_left fun u => (mem_filter.mp u).2.2 e
  have f := free_sub sub g.free
  have lim := p6_limit f p
  have n := g.size
  have cw : w.card = 9 := by
    have d := G.card_nbr_add_miss ha
    have c : w.card = _ := card_union_of_disjoint dis
    omega
  have h : ({a,b} : Vertices) ⊆ s \ w := by
    simp [insert_subset_iff,ha,hb,aw,bw]
  have l : (s \ w).card = 3 := by rw [card_sdiff_of_subset sub,n,cw]
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((s \ w) \ {a,b}).card by
    rw [card_sdiff_of_subset h,l]; simp [ne ab])
  obtain ⟨u,v⟩ := mem_sdiff.mp ht
  obtain ⟨ts,tw⟩ := mem_sdiff.mp u
  simp only [mem_insert,mem_singleton,not_or] at v
  obtain ⟨y,yi,ty⟩ := g.dominates ss ind size ts (fun e => tw (mem_union_right _ e))
  have yw : y ∈ w := mem_union_right _ yi
  have d := p6_min f p cw.ge yw
  have dy := (nbr_small (ss yi) g.free g.hit).2
  rw [eq] at yi
  obtain ⟨ya,yb⟩ := mem_inter.mp yi
  have r : ({t,a,b} : Vertices) ⊆ G.nbr (s \ w) y := by
    simp [insert_subset_iff,nbr,ts,tw,ha,hb,aw,bw,G.symm ty,
      G.symm (mem_filter.mp ya).2,G.symm (mem_filter.mp yb).2]
  have z := card_le_card r
  rw [triple_card v.1 v.2 (ne ab)] at z
  have := deg_split sub G y
  omega

theorem Twelve.endpoints (g : G.Twelve s) (ha : a ∈ s) (hb : b ∈ s)
    (ab : G.adj a b) (m : 3 ≤ (G.nbr s a ∩ G.nbr s b).card) :
    (G.nbr s a).card = 6 ∧ (G.nbr s b).card = 6 := by
  obtain ⟨i,h⟩ := g.three_neighbors ha hb ab m
  exact ⟨g.endpoint ha hb ab rfl h i,g.endpoint hb ha (G.symm ab) (inter_comm ..) h i⟩

end A404254Lean.Graph
