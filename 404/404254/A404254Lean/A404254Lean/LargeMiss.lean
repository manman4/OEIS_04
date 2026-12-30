import A404254Lean.ClassifyMiss

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

theorem diamondEnds (m : u ∈ s) (n : v ∈ s) (e : H.adj u v) (d : t ∈ H.diamond s u v) :
    t ∈ s ∧ (t = u ∨ H.adj u t) ∧ (t = v ∨ H.adj v t) := by
  rw [diamond,mem_insert,mem_insert] at d
  rcases d with rfl|rfl|a'
  · exact ⟨m,.inl rfl,.inr (H.symm e)⟩
  · exact ⟨n,.inr e,.inl rfl⟩
  obtain ⟨l,q'⟩ := mem_inter.mp a'
  exact ⟨(mem_filter.mp l).1,.inr (mem_filter.mp l).2,.inr (mem_filter.mp q').2⟩

theorem Reduced.diamondEdges (g : H.Reduced s) (m : u ∈ s) (n : v ∈ s) (e : H.adj u v)
    (a' : i ∈ H.diamond s u v) (b' : j ∈ H.diamond s u v) (ij : H.adj i j) :
    i = u ∨ i = v ∨ j = u ∨ j = v := by
  rw [diamond,mem_insert,mem_insert] at a' b'
  rcases a' with t'|t'|t'
  · exact .inl t'
  · exact .inr (.inl t')
  exact .inr (.inr (or_iff_not_imp_left.mpr fun h' =>
    (b'.resolve_left h').resolve_right (fun l => (g.diamondShape m n e).2.1 t' l ij)))

theorem missingUnique (m : u ∈ s) (n : v ∈ s) (e : H.adj u v)
    (a' : i ∈ H.diamond s u v) (b' : j ∈ H.diamond s u v) (d : i ≠ j) (off : ¬H.adj i j) :
    i ∈ H.nbr s u ∩ H.nbr s v := by
  obtain ⟨_,l,r'⟩ := diamondEnds m n e b'
  rw [diamond,mem_insert,mem_insert] at a'
  rcases a' with rfl|rfl|z'
  · exact False.elim (d (l.resolve_right off).symm)
  · exact False.elim (d (r'.resolve_right off).symm)
  exact z'

namespace Patch
variable (h : Patch G H V s)
include h

theorem largeMiss (m : x ∈ V \ s) (d : 4 ≤ (G.miss s x).card) :
    (G.miss s x).card = 4 ∧
    ∃ u ∈ s, ∃ v ∈ s, H.adj u v ∧ G.miss s x = H.diamond s u v := by
  obtain ⟨f,c⟩ := h.red.hasChart
  rcases h.classifyMiss c m with ⟨u,um,v,vm,e,sub⟩|⟨i,l,r'⟩
  · have sz := (h.red.diamondShape um vm e).1
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact ⟨by rw [eq,sz],_,um,_,vm,e,eq⟩
  rw [r'] at d
  have lim := card_insert_le (f i) ({f (opposite i)} : Vertices)
  rw [card_singleton] at lim
  omega

end Patch
end A404254Lean.Graph
