import A404254Lean.SquareList

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b c d : ℕ}

theorem Sole.soleSideUnique (p : G.Sole L D z a b) (e : G.adj i j)
    (m : i ∈ L) (n : j ∈ L) (out : i ≠ a) (off : i ≠ b)
    (h : t ∈ ({i,j} : Vertices)) (q : u ∈ ({i,j} : Vertices))
    (zt : G.adj z t) (zu : G.adj z u) : t = u := by
  have no : ¬(i = a ∨ i = b) := not_or.mpr ⟨out,off⟩
  rw [mem_insert,mem_singleton] at h q
  rcases h with rfl|rfl <;> rcases q with rfl|rfl
  · rfl
  · exact False.elim (no (p.only m n e zt zu))
  · exact False.elim (no (p.only m n e zu zt))
  · rfl

theorem SixLink.squareJoint (g : G.SixLink s x L D)
    (u' : G.Sole L D z a b) (v' : G.Sole L D w b c) (ac : a ≠ c)
    (ad : G.adj a d) (h : L \ {i,j} ⊆ ({a,b,c,d} : Vertices)) :
    ∃ t ∈ ({i,j} : Vertices), G.adj z t ∧ G.adj w t := by
  obtain ⟨_,t,m,zt,wt,tb,ta,tc,_,no,_⟩ := g.joinedDuty u'.flipped v' ac
  refine ⟨t,?_,zt,wt⟩
  by_contra k'
  have td := h (mem_sdiff.mpr ⟨m,k'⟩)
  simp [ta,tb,tc] at td
  exact no (td.symm ▸ G.symm ad)

theorem SixLink.sideOverflow (g : G.SixLink s x L D) (m : t ∈ L)
    (p : G.Sole L D z i j) (h : t ∈ ({i,j} : Vertices))
    (a' : a ∈ G.nbr D t) (b' : b ∈ G.nbr D t) (c' : c ∈ G.nbr D t) (d' : d ∈ G.nbr D t)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) (zd : z ≠ d) : False := by
  have tz : z ∈ G.nbr D t := by
    rw [mem_insert,mem_singleton] at h
    exact mem_filter.mpr ⟨p.outer,G.symm (h.elim (fun y => y.symm ▸ p.one)
      (fun y => y.symm ▸ p.two))⟩
  have sub : ({z,a,b,c,d} : Vertices) ⊆ G.nbr D t := by
    simp [insert_subset_iff,tz,a',b',c',d']
  have lim := card_le_card sub
  simp [za,zb,zc,zd,ab,ac,ad,bc,bd,cd] at lim
  have k' := g.linkBudget m
  have l := (g.linkDegree m).1
  omega

end A404254Lean.Graph
