import A404254Lean.FrameIso

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

structure Chart (G : Graph) (s : Vertices) (f : ℕ → ℕ) : Prop extends Relabel I G base f where
  onto : base.image f = s

theorem Reduced.rootedChart (g : G.Reduced s) (m : p ∈ s) (n : x ∈ s) (e : G.adj p x) :
    ∃ f, G.Chart s f ∧ f 10 = p ∧ f 0 = x := by
  have l : G.SmallRegular (G.nbr s p) := by
    refine ⟨by rw [g.regFive m]; decide,?_,(g.local_bound m).1⟩
    intro y h
    obtain ⟨w,t'⟩ := mem_filter.mp h
    rw [common_nbr,g.twoFaces m w t']
  have xm : x ∈ G.nbr s p := mem_filter.mpr ⟨n,e⟩
  obtain ⟨y,ym,xy,_⟩ := l.other_neighbor xm x
  obtain ⟨a,c,h,_⟩ := l.cycle_from xm ym xy (by decide : 1 ≤ 4) (g.regFive m)
  obtain ⟨b,r⟩ := g.makeBelt m c
  obtain ⟨q,w,t',u',v'⟩ := r.lastPole
  have d : G.Frame s p q a b := ⟨r,w,t',u',v'⟩
  exact ⟨_,⟨d.frameIso,d.labelAll⟩,rfl,h⟩

theorem Reduced.atPole (g : G.Reduced s) (m : p ∈ s) :
    ∃ f, G.Chart s f ∧ f 10 = p := by
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < (G.nbr s p).card by rw [g.regFive m]; decide)
  obtain ⟨n,e⟩ := mem_filter.mp h
  obtain ⟨f,t',r,_⟩ := g.rootedChart m n e
  exact ⟨f,t',r⟩

theorem Reduced.hasChart (g : G.Reduced s) : ∃ f, G.Chart s f := by
  obtain ⟨p,m⟩ := card_pos.mp (show 0 < s.card by rw [g.size]; decide)
  obtain ⟨f,t',_⟩ := g.atPole m
  exact ⟨f,t'⟩

namespace Chart
variable (r : G.Chart s f)
include r

theorem onBase (m : i ∈ base) : f i ∈ s := r.onto ▸ mem_image_of_mem f m

theorem indexOf (m : x ∈ s) : ∃ i ∈ base, f i = x := by
  rw [← r.onto] at m
  exact mem_image.mp m

theorem chartEdge (m : i ∈ base) (n : j ∈ base) :
    G.adj (f i) (f j) ↔ I.adj i j := r.edge i m j n

theorem labelEq (m : i ∈ base) (n : j ∈ base) : f i = f j ↔ i = j :=
  ⟨fun e => r.inj m n e,congrArg f⟩

end Chart

end A404254Lean.Graph
