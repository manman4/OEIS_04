import A404254Lean.PathJoint

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

namespace PathSix
variable (p : G.PathSix L f)
include p

theorem pathMiss {a b h r : ℕ} (sz : G.Sole L D z (f a) (f b))
    (seen : G.adj z (f h)) (h₁ : a ≤ 5) (h₂ : b ≤ 5) (h₃ : h ≤ 5) (h₄ : r ≤ 5)
    (d : r ≠ a) (e : r ≠ b) (l : r+1 = h ∨ h+1 = r) : ¬G.adj z (f r) := by
  intro q
  have r' := sz.only (p.mem _ h₄) (p.mem _ h₃) ((p.adj _ h₄ _ h₃).mpr l) q seen
  exact not_or.mpr ⟨p.pathNe _ _ h₄ h₁ d,p.pathNe _ _ h₄ h₂ e⟩ r'

theorem pathNeighbors (g : G.SixLink s x L D)
    (a : G.Sole L D z (f 0) (f 1)) (b : G.Sole L D w (f 1) (f 2))
    (c : G.Sole L D u (f 2) (f 3)) (d : G.Sole L D v (f 3) (f 4)) :
    G.nbr {f 1,f 2,f 4,f 5} z = {f 1,f 5} ∧
    G.nbr {f 1,f 2,f 4,f 5} u = {f 2,f 5} ∧
    G.nbr {f 1,f 2,f 4,f 5} v = {f 4} := by
  have z5 : G.adj z (f 5) := (p.jointAtEnd g 0 (by decide) a b).2.1
  have u5 : G.adj u (f 5) := (p.jointAtEnd g 1 (by decide) b c).2.2
  have v0 : G.adj v (f 0) := (p.jointAtEnd g 2 (by decide) c d).2.2
  have z2 := p.pathMiss (r := 2) a a.two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z4 := p.pathMiss (r := 4) a z5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u1 := p.pathMiss (r := 1) c c.one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u4 := p.pathMiss (r := 4) c c.two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1 := p.pathMiss (r := 1) d v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2 := p.pathMiss (r := 2) d d.one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5 := p.pathMiss (r := 5) d d.two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := show ({f 5} : Vertices) = insert (f 5) ∅ from rfl
  simp only [nbr,h,filter_insert,a.two,c.one,d.two,z5,u5,z2,z4,u1,u4,v1,v2,v5,
    if_true,if_false,filter_empty]
  exact ⟨trivial,trivial,rfl⟩

end PathSix
end A404254Lean.Graph
