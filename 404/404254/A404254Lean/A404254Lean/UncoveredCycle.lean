import A404254Lean.HitFaces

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

theorem uncoveredLink (m : x ∈ V \ s) (l : p ∈ s) :
    ∃ i ∈ H.nbr s p, ∃ j ∈ H.nbr s p, H.adj i j ∧ i ∉ G.miss s x ∧ j ∉ G.miss s x := by
  have no : ¬H.nbr s p ⊆ G.miss s x := by
    intro a'
    have sz := card_le_card a'
    rw [h.red.regFive l] at sz
    have lim := (h.largeMiss m (by omega)).1
    omega
  obtain ⟨u,mu,out⟩ := not_subset.mp no
  have r : H.SmallRegular (H.nbr s p) := by
    refine ⟨by rw [h.red.regFive l]; decide,?_,(h.red.local_bound l).1⟩
    intro y n
    obtain ⟨w,t'⟩ := mem_filter.mp n
    rw [common_nbr,h.red.twoFaces l w t']
  obtain ⟨v,mv,e,_⟩ := r.other_neighbor mu u
  obtain ⟨f,c,rfl,_⟩ := r.cycle_from mu mv e (by decide : 1 ≤ 4) (h.red.regFive l)
  by_contra bad
  have cov (i j : ℕ) (a' : i ≤ 4) (b' : j ≤ 4)
      (q' : H.adj (f i) (f j)) : f i ∈ G.miss s x ∨ f j ∈ G.miss s x := by
    by_contra! z'
    exact bad ⟨_,c.mem i a',_,c.mem j b',q',z'⟩
  have a' := (cov 0 1 (by decide) (by decide)
    ((c.adj _ (by decide) _ (by decide)).mpr (by decide))).resolve_left out
  have b' := (cov 0 4 (by decide) (by decide)
    ((c.adj _ (by decide) _ (by decide)).mpr (by decide))).resolve_left out
  have d (i j : ℕ) (a : i ≤ 4) (b : j ≤ 4) (q' : i ≠ j) : f i ≠ f j :=
    fun eq => q' (c.inj _ a _ b eq)
  rcases cov 2 3 (by decide) (by decide)
    ((c.adj _ (by decide) _ (by decide)).mpr (by decide)) with t'|t'
  · exact d 1 2 (by decide) (by decide) (by decide) (h.missedMatching m b' a' t'
      (d 4 1 (by decide) (by decide) (by decide)) (d 4 2 (by decide) (by decide) (by decide))
      (by rw [c.adj 4 (by decide) 1 (by decide)]; decide)
      (by rw [c.adj 4 (by decide) 2 (by decide)]; decide))
  exact d 4 3 (by decide) (by decide) (by decide) (h.missedMatching m a' b' t'
    (d 1 4 (by decide) (by decide) (by decide)) (d 1 3 (by decide) (by decide) (by decide))
    (by rw [c.adj 1 (by decide) 4 (by decide)]; decide)
    (by rw [c.adj 1 (by decide) 3 (by decide)]; decide))

end Patch
end A404254Lean.Graph
