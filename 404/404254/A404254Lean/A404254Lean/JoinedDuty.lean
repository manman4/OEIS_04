import A404254Lean.SingleDuty

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace SixLink
variable (g : G.SixLink s x L D)
include g

theorem joinedDuty (a : G.Sole L D z i j) (b : G.Sole L D w i k) (jk : j ≠ k) :
    G.adj z w ∧ ∃ t ∈ L, G.adj z t ∧ G.adj w t ∧
      t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ ¬G.adj t i ∧ ¬G.adj t j ∧ ¬G.adj t k := by
  have zw := a.different b jk
  have sub : insert z (insert w (L.erase i)) ⊆ s := insert_subset (g.dm a.outer).1
    (insert_subset (g.dm b.outer).1 (fun _ m => (g.lm (mem_erase.mp m).2).1))
  have noZ : z ∉ insert w (L.erase i) :=
    fun e => g.outside a.outer (mem_erase.mp ((mem_insert.mp e).resolve_left zw)).2
  have noW : w ∉ L.erase i := fun e => g.outside b.outer (mem_erase.mp e).2
  have hit := g.base.hit _ sub (by
    rw [card_insert_of_notMem noZ,card_insert_of_notMem noW,card_erase_of_mem a.first,g.six])
  have nt : ¬G.tri (L.erase i) := fun e => g.linkThin (tri_mono (erase_subset ..) e)
  obtain ⟨e,t',d⟩ := (((pair_triangle.mp hit).resolve_left nt).resolve_left
    a.eraseFirst).resolve_left b.eraseFirst
  obtain ⟨h,f⟩ := mem_inter.mp d
  obtain ⟨m,zt⟩ := mem_filter.mp h
  obtain ⟨ti,tl⟩ := mem_erase.mp m
  have wt := (mem_filter.mp f).2
  have tj : t' ≠ j := by
    rintro rfl
    exact jk ((b.only tl a.first (G.symm a.edge) wt b.one).resolve_left ti)
  have tk : t' ≠ k := by
    rintro rfl
    exact jk.symm ((a.only tl b.first (G.symm b.edge) zt a.one).resolve_left ti)
  have q := a.avoid tl zt ti tj
  exact ⟨e,t',tl,zt,wt,ti,tj,tk,q.1,q.2,(b.avoid tl wt ti tk).2⟩

end SixLink
end A404254Lean.Graph
