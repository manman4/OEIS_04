import A404254Lean.ForcedEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem pathContradiction (f : G.PathFrame I O a b x u v y z) : False := by
  obtain ⟨c,d,e,all,cd,ce,_,cv,cz,_,dx,_,ey,ex,dy⟩ := p.framePalette f
  have hc : c ∈ I := by rw [← all]; simp
  have hd : d ∈ I := by rw [← all]; simp
  have he : e ∈ I := by rw [← all]; simp
  have colors' : ∀ i ∈ I, i = c ∨ i = d ∨ i = e := by
    intro i h
    rwa [← all,mem_insert,mem_insert,mem_singleton] at h
  obtain ⟨cy,dz⟩ := p.pathForced f all cv ex dy
  obtain ⟨w,wb,yw,only⟩ := p.leafAcross f hc he ce cy ey
  obtain ⟨t,tb,ws⟩ : ∃ t ∈ G.nbr O b, w ≠ t := by
    by_contra! h
    have l : G.nbr O b ⊆ {w} := fun i m => mem_singleton.mpr (h i m).symm
    have b' := card_le_card l
    rw [p.swapEnds.sideSize,card_singleton] at b'
    omega
  have right : G.nbr O b = {w,t} :=
    (eq_of_subset_of_card_le (insert_subset wb (singleton_subset_iff.mpr tb))
      (by simp [p.swapEnds.sideSize,ws])).symm
  have edge : G.adj w t := by
    obtain ⟨i,m,j,n,h⟩ := (p.frameBounds f).2.2.2.2
    rw [right,mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl <;> rcases n with rfl|rfl
    all_goals first | exact h | exact G.symm h | exact False.elim (ne h rfl)
  have ny : ¬G.adj t y := fun h => ws (only _ tb (G.symm h)).symm
  have ym : y ∈ G.rest O b a := by rw [rest,union_comm]; exact f.my
  have zm : z ∈ G.rest O b a := by rw [rest,union_comm]; exact f.mz
  have xm : x ∈ G.rest O b a := by rw [rest,union_comm]; exact f.mx
  have tz := (p.swapEnds.nonedgePaint tb ym zm f.diff f.off).resolve_left (fun h => ny h.1)
  have final : G.adj x t → G.adj d t → False :=
    fun xt dt => p.forbidMono hd (mem_sdiff.mp f.mx).1 (mem_sdiff.mp f.mz).1
      (mem_filter.mp tb).1 f.xz xt (G.symm tz.1) dx dz dt
  by_cases cx : G.adj c x
  · have used {q : ℕ} (qb : q ∈ G.nbr O b) :=
      p.colorUsed hc (u:=v) (by simp [f.left]) f.mx f.my f.mz
        (ne f.xy) (ne f.xz) f.diff cv cx cy cz qb
    obtain ⟨k,m,ky,kw⟩ := yw.2
    have ew : G.adj e w := by
      rcases colors' k m with q|q|q
      · exact False.elim (used wb (q ▸ kw))
      · exact False.elim (dy (q ▸ ky))
      exact q ▸ kw
    obtain ⟨j,h,jt,_⟩ := tz.2
    have dt : G.adj d t := by
      rcases colors' j h with q|q|q
      · exact False.elim (used tb (q ▸ jt))
      · exact q ▸ jt
      exact False.elim (p.swapEnds.sideSeparate right edge he ew (q ▸ jt))
    obtain ⟨r,rb,⟨xr,i,hi,ix,ir⟩,_⟩ := p.pathAcross f hc hd cd cx dx
    have dr : G.adj d r := by
      rcases colors' i hi with q|q|q
      · exact False.elim (used rb (q ▸ ir))
      · exact q ▸ ir
      exact False.elim (ex (q ▸ ix))
    rw [right,mem_insert,mem_singleton] at rb
    rcases rb with q|q
    · exact p.swapEnds.sideSeparate right edge hd (q ▸ dr) dt
    exact final (q ▸ xr) dt
  rcases p.swapEnds.paintFork ym xm (ne f.xy).symm tb ny with h|h
  · obtain ⟨i,m,ix,iy⟩ := h.2
    rcases colors' i m with q|q|q
    · exact cx (q ▸ ix)
    · exact dy (q ▸ iy)
    exact ex (q ▸ ix)
  obtain ⟨xt,i,m,ix,it⟩ := h
  rcases colors' i m with q|q|q
  · exact cx (q ▸ ix)
  · exact final xt (q ▸ it)
  exact ex (q ▸ ix)

theorem noRestPath (l : G.nbr O a = {u,v}) (uv : G.adj u v)
    (m : x ∈ G.rest O a b) (n : y ∈ G.rest O a b) (r : z ∈ G.rest O a b)
    (xy : G.adj x y) (xz : G.adj x z) (yz : y ≠ z) : False := by
  have off : ¬G.adj y z := fun e => p.restThin l uv ⟨_,m,_,n,_,r,xy,xz,e⟩
  obtain ⟨_,_,_,_,f⟩ := p.path_normal l uv m n r xy xz yz off
  exact p.pathContradiction f

end Pages
end A404254Lean.Graph
