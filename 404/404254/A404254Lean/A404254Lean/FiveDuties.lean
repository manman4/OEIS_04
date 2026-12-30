import A404254Lean.PickEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

theorem SixLink.everySole (g : G.SixLink s x L D) {a b : ℕ → ℕ} (c : G.EdgeList L 5 a b)
    (m : i ∈ L) (n : j ∈ L) (e : G.adj i j) : ∃ z, G.Sole L D z i j := by
  obtain ⟨d,p⟩ := g.pickEdges c
  have sub : D.image d ⊆ range 5 := image_subset_iff.mpr fun _ h => mem_range.mpr (p.sees _ h).1
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn p.inj,g.five,card_range])
  have one (k : ℕ) (q : k < 5) : ∃ z, G.Sole L D z (a k) (b k) := by
    obtain ⟨z,h,r⟩ := mem_image.mp (show k ∈ D.image d by rw [eq]; exact mem_range.mpr q)
    obtain ⟨_,za,zb⟩ := p.sees _ h
    rw [r] at za zb
    obtain ⟨u,v,t'⟩ := c.edge _ q
    refine ⟨z,h,u,v,t',za,zb,?_⟩
    intro f l fl ll a' b' c'
    obtain ⟨o,oo,or'⟩ := c.covers fl ll a'
    have both : G.adj z (a o) ∧ G.adj z (b o) := by
      rcases or' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨b',c'⟩
      · exact ⟨c',b'⟩
    have ko := g.indexUnique c p h both.1 both.2 (by rw [eq]; exact mem_range.mpr oo)
    rw [← r,ko]
    exact or'.imp And.left And.right
  obtain ⟨k,q,u⟩ := c.covers m n e
  obtain ⟨z,h⟩ := one k q
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨z,h⟩
  · exact ⟨z,h.flipped⟩

end A404254Lean.Graph
