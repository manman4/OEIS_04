import A404254Lean.RestCapacity

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem leafBoth (f : G.PathFrame I O a b x u v y z) : G.adj v y := by
  by_contra no
  obtain ⟨c,d,e,all,cd,_,_,cv,cz,du,dx,_,_,ex,dy⟩ := p.framePalette f
  have hc : c ∈ I := by rw [← all]; simp
  have hd : d ∈ I := by rw [← all]; simp
  have he : e ∈ I := by rw [← all]; simp
  have va : v ∈ G.nbr O a := by simp [f.left]
  obtain ⟨i,m,ix,iy⟩ := p.side_gap va f.mx f.my (ne f.xy) f.vx no
  have ic : i = c := by
    rw [← all,mem_insert,mem_insert,mem_singleton] at m
    rcases m with m|m|m
    · exact m
    · exact False.elim (dy (m ▸ iy))
    · exact False.elim (ex (m ▸ ix))
  subst i
  have used {w : ℕ} (b' : w ∈ G.nbr O b) := p.colorUsed hc va f.mx f.my f.mz (ne f.xy) (ne f.xz) f.diff cv ix iy cz b'
  obtain ⟨w,wb,⟨xw,j,mj,jx,jw⟩,_⟩ := p.pathAcross f hc hd cd ix dx
  have jd : j = d := by
    rw [← all,mem_insert,mem_insert,mem_singleton] at mj
    rcases mj with q|q|q
    · exact False.elim (used wb (q ▸ jw))
    · exact q
    exact False.elim (ex (q ▸ jx))
  subst j
  have ny : y ∈ G.rest O b a := by rw [rest,union_comm]; exact f.my
  have nz : z ∈ G.rest O b a := by rw [rest,union_comm]; exact f.mz
  have only : ∀ t ∈ G.nbr O b, G.adj e t := by
    intro t tb
    have alt : ∀ k ∈ I, G.adj k t → k = d ∨ k = e := by
      intro k km kt
      rw [← all,mem_insert,mem_insert,mem_singleton] at km
      exact km.resolve_left (fun q => used tb (q ▸ kt))
    rcases p.swapEnds.nonedgePaint tb ny nz f.diff f.off with h|h
    · obtain ⟨_,k,km,kt,ky⟩ := h
      rcases alt k km kt with q|q
      · exact False.elim (dy (q ▸ ky))
      · exact q ▸ kt
    obtain ⟨tz,k,km,kt,kz⟩ := h
    rcases alt k km kt with q|q
    · subst k
      by_cases eq : t = w
      · subst t
        exact False.elim (p.forbidMono hd (mem_sdiff.mp f.mx).1 (mem_sdiff.mp f.mz).1
          (mem_filter.mp wb).1 f.xz xw (G.symm tz) dx kz jw)
      have sub : ({u,x,w,z,t} : Vertices) ⊆ G.nbr O d := by
        have ua : u ∈ G.nbr O a := by simp [f.left]
        simp [insert_subset_iff,nbr,(mem_filter.mp ua).1,(mem_sdiff.mp f.mx).1,
          (mem_filter.mp wb).1,(mem_sdiff.mp f.mz).1,(mem_filter.mp tb).1,du,dx,jw,kz,kt]
      have ua : u ∈ G.nbr O a := by simp [f.left]
      have tw : ∀ h ∈ G.nbr O b, u ≠ h ∧ x ≠ h ∧ z ≠ h := by
        intro h hb
        exact ⟨fun l => disjoint_left.mp p.sidesApart ua (l.symm ▸ hb),
          fun l => (mem_sdiff.mp f.mx).2 (mem_union_right _ (l.symm ▸ hb)),
          fun l => (mem_sdiff.mp f.mz).2 (mem_union_right _ (l.symm ▸ hb))⟩
      have uz' : u ≠ z := fun l => (mem_sdiff.mp f.mz).2 (mem_union_left _ (l ▸ ua))
      have bound := (card_le_card sub).trans (p.colorLimit hd)
      simp [ne f.ux.1,uz',ne xw,ne f.xz,(ne tz).symm,(tw w wb).1,(tw t tb).1,
        (tw t tb).2.1,(tw w wb).2.2.symm,Ne.symm eq] at bound
    exact q ▸ kt
  obtain ⟨t,r,e'⟩ := (p.frameBounds f).2.2.2.2
  obtain ⟨q,h,k⟩ := e'
  exact p.swapEnds.sideInd he (mem_filter.mpr ⟨r,only _ r⟩)
    (mem_filter.mpr ⟨h,only _ h⟩) k

end Pages
end A404254Lean.Graph
