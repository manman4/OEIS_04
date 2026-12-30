import A404254Lean.CyclicSix

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b d : ℕ → ℕ}

theorem SixLink.oneException (g : G.SixLink s x L D) (c : G.EdgeList L 6 a b)
    (p : G.Picks D 6 a b d) {r : ℕ} (hr : r < 6)
    (h : ∀ k < 6, k ≠ r → k ∈ D.image d) :
    ∃ o, ∀ z ∈ D, d z ≠ o → G.Sole L D z (a (d z)) (b (d z)) := by
  by_cases e : ∃ w ∈ D, G.adj w (a r) ∧ G.adj w (b r)
  · obtain ⟨w,m,wa,wb⟩ := e
    obtain ⟨al,bl,ab⟩ := c.edge _ hr
    refine ⟨d w,fun z n off => g.soleExcept c p h n ?_⟩
    rintro ⟨za,zb⟩
    exact off (congrArg d (g.dutyUnique al bl ab n m za zb wa wb))
  exact ⟨r,fun z n _ => g.soleExcept c p h n fun q => e ⟨z,n,q⟩⟩

theorem oppositeJoints (r o : ℕ) :
    ∃ i : ℕ, i % 6 ≠ r ∧ (i+1) % 6 ≠ r ∧ (i+3) % 6 ≠ r ∧ (i+4) % 6 ≠ r ∧
      i % 6 ≠ o ∧ (i+1) % 6 ≠ o := by
  by_cases e : (r+1) % 6 = o ∨ (r+2) % 6 = o
  · exact ⟨r+4,by omega⟩
  exact ⟨r+1,by omega⟩

theorem Picks.findSix {f : ℕ → ℕ} (p : G.Picks D 6 (pos6 f) (next6 f) d) (i : ℕ)
    (m : i % 6 ∈ D.image d) :
    ∃ z ∈ D, d z = i % 6 ∧ G.adj z (pos6 f i) ∧ G.adj z (pos6 f (i+1)) := by
  obtain ⟨z,h,e⟩ := mem_image.mp m
  obtain ⟨_,q,t'⟩ := p.sees _ h
  rw [e] at q t'
  have eq : next6 f (i%6) = pos6 f (i+1) := by
    unfold next6 pos6
    apply congrArg f
    omega
  rw [eq] at t'
  exact ⟨z,h,e,by simpa [pos6] using q,t'⟩

end A404254Lean.Graph
