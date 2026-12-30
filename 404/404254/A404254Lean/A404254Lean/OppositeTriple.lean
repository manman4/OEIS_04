import A404254Lean.Patch

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

theorem tripleSeparation (sub : A ⊆ base) (size : A.card = 3) (h : I.indep A)
    (m : i ∈ A) : opposite i ∉ A := by
  intro o
  have b : A ⊆ {i,opposite i} := by
    intro j n
    by_cases d : j = i
    · exact mem_insert.mpr (.inl d)
    have q' := (oppPartition (sub m) (sub n)).mp ⟨d,h m n⟩
    exact mem_insert.mpr (.inr (mem_singleton.mpr (q'.resolve_right (h o n))))
  have l := card_le_card b
  simp [size,(oppNe (sub m)).symm] at l

theorem extraIndep (sub : A ⊆ base) (size : A.card = 3) (h : I.indep A)
    (q' : G.ExtraAllowed f) : G.indep (A.image f) := by
  intro x u' y v' e
  obtain ⟨i,m,rfl⟩ := mem_image.mp u'
  obtain ⟨j,n,rfl⟩ := mem_image.mp v'
  have d := (q' _ (sub m) _ (sub n) e).resolve_left (h m n)
  exact tripleSeparation sub size h m (d ▸ n)

namespace Patch
variable (h : Patch G H V s)
include h

theorem oppositeTriple (sub : A ⊆ s) (size : A.card = 3) (a' : H.indep A) :
    G.indep A ∧ ∃ B ⊆ s, B.card = 3 ∧ Disjoint A B ∧ G.indep B := by
  obtain ⟨f,c⟩ := h.red.hasChart
  obtain ⟨L,m,rfl⟩ := Relabel.lift_subset (s := base) (u := A) (f := f) (by rw [c.onto]; exact sub)
  have r := c.toRelabel.sub m
  have t' := r.independent.mp a'
  rw [r.size] at size
  have y' := oppRelabel.sub m
  have n : L.image opposite ⊆ base := image_subset_iff.mpr fun _ u' => anti_mem (m u')
  have l := y'.size.trans size
  refine ⟨extraIndep m size t' (h.extras c),_,image_subset_iff.mpr
    (fun _ u' => c.onBase (n u')),(c.toRelabel.sub n).size.trans l,
    imageSeparate c.inj m n ?_,extraIndep n l (y'.independent.mpr t') (h.extras c)⟩
  apply disjoint_left.mpr
  intro j u' v'
  obtain ⟨i,w',rfl⟩ := mem_image.mp v'
  exact tripleSeparation m size t' w' u'

end Patch
end A404254Lean.Graph
