import A404254Lean.JoinedDuty

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace SixLink
variable (g : G.SixLink s x L D)
include g

theorem linkBudget (m : t ∈ L) : (G.nbr L t).card + (G.nbr D t).card ≤ 5 := by
  have h := deg_split (show L ⊆ s from fun _ e => (g.lm e).1) G t
  have d := (g.base.local_bound (g.lm m).1).2
  have sub : insert x (G.nbr D t) ⊆ G.nbr (s \ L) t := by
    apply insert_subset
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨g.center,fun e => G.loop x (g.lm e).2⟩,
        G.symm (g.lm m).2⟩
    exact filter_subset_filter _ fun _ e => mem_sdiff.mpr ⟨(g.dm e).1,g.outside e⟩
  have lim := card_le_card sub
  rw [card_insert_of_notMem (show x ∉ G.nbr D t from fun e => (g.dm (mem_filter.mp e).1).2.1 rfl)] at lim
  omega

theorem noFourDuties (m : t ∈ L) (a : z ∈ G.nbr D t) (b : w ∈ G.nbr D t)
    (c : u ∈ G.nbr D t) (d : v ∈ G.nbr D t) (zw : z ≠ w) (zu : z ≠ u) (zv : z ≠ v)
    (wu : w ≠ u) (wv : w ≠ v) (uv : u ≠ v) : (G.nbr L t).card ≤ 1 := by
  have sub : ({z,w,u,v} : Vertices) ⊆ G.nbr D t := by simp [insert_subset_iff,a,b,c,d]
  have h := card_le_card sub
  simp [zw,zu,zv,wu,wv,uv] at h
  have r := g.linkBudget m
  omega

theorem dutyObstruction (a : G.Sole L D z i j) (b : G.Sole L D w i k) (jk : j ≠ k)
    (m : t ∈ L) (zt : G.adj z t) (wt : G.adj w t) (ti : t ≠ i) (tj : t ≠ j) (tk : t ≠ k)
    (c : u ∈ G.nbr D t) (d : v ∈ G.nbr D t)
    (r : (G.nbr L t ∩ G.nbr L u).Nonempty) (q : (G.nbr L t ∩ G.nbr L v).Nonempty)
    (deg : 2 ≤ (G.nbr L t).card) : u = v := by
  have other : ∀ {f l y : ℕ}, G.Sole L D f i l → G.adj f t → t ≠ l →
      (G.nbr L t ∩ G.nbr L y).Nonempty → f ≠ y := by
    rintro f l y e ft tl ⟨o,h⟩ rfl
    obtain ⟨p',q'⟩ := mem_inter.mp h
    exact (not_or.mpr ⟨ti,tl⟩) (e.only m (mem_filter.mp p').1 (mem_filter.mp p').2
      ft (mem_filter.mp q').2)
  by_contra uv
  have lim := g.noFourDuties m (mem_filter.mpr ⟨a.outer,G.symm zt⟩)
    (mem_filter.mpr ⟨b.outer,G.symm wt⟩) c d (a.different b jk)
    (other a zt tj r) (other a zt tj q) (other b wt tk r) (other b wt tk q) uv
  omega

end SixLink
end A404254Lean.Graph
