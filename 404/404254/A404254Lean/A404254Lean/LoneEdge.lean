import A404254Lean.ExcludePath

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}

structure LoneEdge (G : Graph) (O : Vertices) (a b x y z : ℕ) : Prop where
  mx : x ∈ G.rest O a b
  my : y ∈ G.rest O a b
  mz : z ∈ G.rest O a b
  xy : G.adj x y
  xz : x ≠ z
  yz : y ≠ z
  noX : ¬G.adj x z
  noY : ¬G.adj y z

theorem LoneEdge.revSides (h : G.LoneEdge O a b x y z) : G.LoneEdge O b a x y z := by
  have r : G.rest O b a = G.rest O a b := by rw [rest,union_comm,rest]
  exact ⟨r.symm ▸ h.mx,r.symm ▸ h.my,r.symm ▸ h.mz,h.xy,h.xz,h.yz,h.noX,h.noY⟩

namespace Pages
variable (p : G.Pages s a b I O)
include p

theorem lastShape (l : G.nbr O a = {u,v}) (uv : G.adj u v) :
    ∃ x y z, G.LoneEdge O a b x y z ∧ G.rest O a b = {x,y,z} := by
  obtain ⟨x,m,y,n,xy⟩ := p.restEdge
  have c : (G.rest O a b).card = 3 := p.restSize.2.2
  have sub : ({x,y} : Vertices) ⊆ G.rest O a b :=
    insert_subset m (singleton_subset_iff.mpr n)
  obtain ⟨z,h⟩ := card_pos.mp (show 0 < (G.rest O a b \ {x,y}).card by
    rw [card_sdiff_of_subset sub,c]; simp [ne xy])
  obtain ⟨r,d⟩ := mem_sdiff.mp h
  simp only [mem_insert,mem_singleton,not_or] at d
  refine ⟨x,y,z,⟨m,n,r,xy,(Ne.symm d.1),(Ne.symm d.2),fun e => ?_,fun e => ?_⟩,?_⟩
  · exact p.noRestPath l uv m n r xy e (Ne.symm d.2)
  · exact p.noRestPath l uv n m r (G.symm xy) e (Ne.symm d.1)
  · symm
    exact eq_of_subset_of_card_le (insert_subset m (insert_subset n (singleton_subset_iff.mpr r)))
      (by rw [triple_card (ne xy) (Ne.symm d.1) (Ne.symm d.2),c])

end Pages
end A404254Lean.Graph
