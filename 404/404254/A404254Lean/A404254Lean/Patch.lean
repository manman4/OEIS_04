import A404254Lean.OutsideTriples

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

/-- G is the original graph on V. H is the trimmed graph on the twelve vertices s. -/
structure Patch (G H : Graph) (V s : Vertices) : Prop where
  sub : s ⊆ V
  hit : G.hits V 7
  free : G.free V 5
  innerFree : G.free s 4
  red : H.Reduced s
  back : ∀ {x y}, x ∈ s → y ∈ s → H.adj x y → G.adj x y

theorem Twelve.patch (g : G.Twelve s) (sub : s ⊆ V)
    (hit : G.hits V 7) (free : G.free V 5) : Patch G (G.trim s) V s :=
  ⟨sub,hit,free,g.free,g.trim_reduced,fun _ _ e => e.1⟩

namespace Patch
variable (h : Patch G H V s)
include h

theorem extras (c : H.Chart s f) : G.ExtraAllowed f := c.allExtras h.back h.innerFree

theorem unchanged (m : A ⊆ s) : G.tri A ↔ H.tri A := by
  obtain ⟨f,c⟩ := h.red.hasChart
  exact c.sameFaces h.back (h.extras c) m

theorem twoSpares (m : x ∈ s) (n : y ∈ s) (e : H.adj x y) :
    ∃ A B : Vertices, Disjoint A B ∧
      (A ⊆ s ∧ A.card = 3 ∧ G.indep A ∧ Disjoint A (H.diamond s x y)) ∧
      (B ⊆ s ∧ B.card = 3 ∧ G.indep B ∧ Disjoint B (H.diamond s x y)) := by
  obtain ⟨f,c,rfl,rfl⟩ := h.red.rootedChart m n e
  obtain ⟨_,a',b',d⟩ := spareTable
  exact ⟨_,_,imageSeparate c.inj a'.1 b'.1 d,c.safeImage (h.extras c) a',c.safeImage (h.extras c) b'⟩

end Patch
end A404254Lean.Graph
