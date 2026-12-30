import A404254Lean.FourColors

namespace A404254Lean.Graph.Pages
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b : ℕ} {x : ℕ → ℕ}
variable (p : G.Pages s a b I O)
include p

theorem second46 (c : G.compl.CycleOrder O 6 x) (r : G.nbr O b = {x 2,x 3})
    (l : G.nbr O a = {x 0,x 1}) (h : G.hits O 5)
    {d : ℕ} (m : d ∈ I) (e : G.adj d (x 0)) :
    ∃ i ∈ I, i ≠ d ∧ G.adj i (x 4) ∧ G.adj i (x 6) := by
  obtain ⟨i,w,t,g⟩ := p.pairColor c r (u:=6) (v:=0) (by decide) d
  have no : ¬G.adj i (x 0) := fun y =>
    t ((p.sideUnique h (v:=x 0) (by simp [l])).equal w y m e)
  refine ⟨i,w,t,?_⟩
  obtain ⟨u,hu,v,hv,uv⟩ := g
  obtain ⟨um,iu⟩ := mem_filter.mp hu
  obtain ⟨vm,iv⟩ := mem_filter.mp hv
  have e45 : ¬G.adj (x 4) (x 5) := by rw [c.original (by decide) (by decide)]; decide
  have e56 : ¬G.adj (x 5) (x 6) := by rw [c.original (by decide) (by decide)]; decide
  simp only [mem_union,mem_insert,mem_singleton] at um vm
  rcases um with (rfl|rfl)|(rfl|rfl) <;> rcases vm with (rfl|rfl)|(rfl|rfl)
  all_goals first | exact ⟨iu,iv⟩ | exact ⟨iv,iu⟩ | exact False.elim (ne uv rfl) |
    exact False.elim (e45 uv) | exact False.elim (e56 uv) | exact False.elim (no iu) |
    exact False.elim (no iv) | exact False.elim (e45 (G.symm uv)) |
    exact False.elim (e56 (G.symm uv))

theorem no23 (c : G.compl.CycleOrder O 6 x) (h : G.hits O 5)
    (l : G.nbr O a = {x 0,x 1}) (r : G.nbr O b = {x 2,x 3}) : False := by
  obtain ⟨i,mi,i6,i1⟩ := p.ringGap c (i:=6) (j:=0) (k:=1) r (by decide) (by decide) (by decide)
  obtain ⟨j,mj,j2,j4⟩ := p.swapEnds.ringGap c (i:=2) (j:=3) (k:=4) l (by decide) (by decide) (by decide)
  obtain ⟨k,mk,k4,k6⟩ := p.ringGap c (i:=4) (j:=5) (k:=6) r (by decide) (by decide) (by decide)
  obtain ⟨d,md,_,d0⟩ := p.ringGap c (i:=5) (j:=6) (k:=0) r (by decide) (by decide) (by decide)
  have ex : ∀ z ∈ I, G.adj z (x 4) → G.adj z (x 6) → z ≠ i ∧ z ≠ j := by
    intro z m u v
    constructor
    · rintro rfl
      exact p.forbidMono m (c.mem 1 (by decide)) (c.mem 4 (by decide)) (c.mem 6 le_rfl)
        (by rw [c.original (by decide) (by decide)]; decide)
        (by rw [c.original (by decide) (by decide)]; decide)
        (by rw [c.original (by decide) (by decide)]; decide) i1 u v
    · rintro rfl
      exact p.forbidMono m (c.mem 2 (by decide)) (c.mem 4 (by decide)) (c.mem 6 le_rfl)
        (by rw [c.original (by decide) (by decide)]; decide)
        (by rw [c.original (by decide) (by decide)]; decide)
        (by rw [c.original (by decide) (by decide)]; decide) j2 u v
  have ij : i ≠ j := by
    rintro rfl
    exact (ex i mi j4 i6).1 rfl
  have ki := ex k mk k4 k6
  have all : ({k,i,j} : Vertices) = I := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mi,mj,mk]
    · rw [triple_card ki.1 ki.2 ij,p.count]
  have only : ∀ z ∈ I, z ≠ i → z ≠ j → z = k := by
    intro z u v w
    rw [← all,mem_insert,mem_insert,mem_singleton] at u
    exact u.resolve_right (fun t => t.elim v w)
  have di : d ≠ i := fun e => p.diff01 c r l h md d0 (e.symm ▸ i1)
  have dj : d ≠ j := by
    rintro rfl
    exact p.forbidMono md (c.mem 0 (by decide)) (c.mem 2 (by decide)) (c.mem 4 (by decide))
      (by rw [c.original (by decide) (by decide)]; decide)
      (by rw [c.original (by decide) (by decide)]; decide)
      (by rw [c.original (by decide) (by decide)]; decide) d0 j2 j4
  obtain ⟨z,mz,zd,z4,z6⟩ := p.second46 c r l h md d0
  have t := ex z mz z4 z6
  exact zd ((only _ mz t.1 t.2).trans (only _ md di dj).symm)

theorem atLeastOneSide : G.hasEdge (G.nbr O a) ∨ G.hasEdge (G.nbr O b) := by
  by_contra! e
  have l := indep_no_edge.mpr e.1
  have r := indep_no_edge.mpr e.2
  have h := p.outerHits l r
  obtain ⟨x,c,u,v|v⟩ := p.sideOrder l r
  · exact p.no23 c h u v
  · exact p.no34 c h u v

end A404254Lean.Graph.Pages
