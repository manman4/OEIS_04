import A404254Lean.UncoveredCycle

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

namespace Patch
variable (h : Patch G H V s)
include h

theorem forceCenter (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y)
    (l : p ∈ s) (avoid : ∀ t ∈ G.miss s x, t ≠ p ∧ ¬H.adj p t) : p ∈ G.miss s y := by
  by_contra r
  obtain ⟨u,um,v,vm,e,nu,nv⟩ := h.uncoveredLink n l
  obtain ⟨us,pu⟩ := mem_filter.mp um
  obtain ⟨vs,pv⟩ := mem_filter.mp vm
  exact not_or.mpr ⟨nu,nv⟩ (h.coveredTriple m n xy l us vs pu pv e
    (fun d => (avoid _ d).1 rfl) (fun d => (avoid _ d).2 pu)
    (fun d => (avoid _ d).2 pv) r)

theorem forceOpp (c : H.Chart s f) (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y)
    (l : i ∈ base) (sub : ∀ t ∈ G.miss s x, t = f i ∨ H.adj (f i) t) :
    f (opposite i) ∈ G.miss s y := by
  apply h.forceCenter m n xy (c.onBase (anti_mem l))
  intro t q'
  have r := c.splitPoles (anti_mem l) (G.miss_subset s x q')
  rw [oppTwice l] at r
  exact r.mpr (sub _ q')

theorem forceOppEdge (c : H.Chart s f) (m : x ∈ V \ s) (n : y ∈ V \ s) (xy : G.adj x y)
    (l : i ∈ base) (d : j ∈ base) (e : H.adj (f i) (f j))
    (sub : G.miss s x ⊆ H.diamond s (f i) (f j)) :
    f (opposite i) ∈ G.miss s y ∧ f (opposite j) ∈ G.miss s y := by
  have a' := c.onBase l
  have b' := c.onBase d
  exact ⟨h.forceOpp c m n xy l (fun _ z' => (diamondEnds a' b' e (sub z')).2.1),
    h.forceOpp c m n xy d (fun _ z' => (diamondEnds a' b' e (sub z')).2.2)⟩

theorem indexedCover (c : H.Chart s f) (m : x ∈ V \ s) :
    (∃ i ∈ base, ∃ j ∈ base, H.adj (f i) (f j) ∧ G.miss s x ⊆ H.diamond s (f i) (f j)) ∨
    PolePair f (G.miss s x) := by
  rcases h.classifyMiss c m with ⟨u,q',v,d,e,sub⟩|k'
  · obtain ⟨i,hi,rfl⟩ := c.indexOf q'
    obtain ⟨j,hj,rfl⟩ := c.indexOf d
    exact .inl ⟨i,hi,j,hj,e,sub⟩
  exact .inr k'

end Patch
end A404254Lean.Graph
