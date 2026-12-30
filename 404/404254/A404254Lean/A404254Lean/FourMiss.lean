import A404254Lean.FarPair

/-! When C has size four, each vertex misses a nonempty part of C.
For an independent triple these three parts are disjoint. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v)
include h

theorem linkSmall (m : x ∈ R) : (G.nbr C x).card ≤ 3 := by
  have sub : G.nbr C x ⊆ G.nbr V x := fun _ a' =>
    mem_filter.mpr ⟨(h.cmem (mem_filter.mp a').1).1,(mem_filter.mp a').2⟩
  exact Nat.le_of_lt_succ (nbr_free (h.rmem m).1 h.free _ sub
    (clique_sub (nbr_subset ..) h.farClique))

theorem missesSome (n : C.card = 4) (m : x ∈ R) : ∃ i ∈ C, ¬G.adj x i := by
  by_contra! e
  have q' : C ⊆ G.nbr C x := fun i hi => mem_filter.mpr ⟨hi,e i hi⟩
  have := (card_le_card q').trans (h.linkSmall m)
  omega

theorem separateAt (n : 2 ≤ C.card) (gap : ∃ j ∈ C, ¬G.adj z j) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z)
    (hi : i ∈ C) (a' : ¬G.adj x i) : G.adj y i := by
  by_contra b'
  obtain ⟨j',mj,e⟩ := gap
  have sub : ({x,y,z} : Vertices) ⊆ R := by simp [insert_subset_iff,mx,my,mz]
  have ind : G.indep {x,y,z} := indep_insert (indep_pair yz.2) (by
    simp only [mem_insert,mem_singleton]; rintro _ (rfl|rfl); exact xy.2; exact xz.2)
  have all : ∀ k ∈ C, i ≠ k → G.adj z i ∧ G.adj z k := by
    intro l ml d
    obtain ⟨w',mw,wi,wk⟩ := h.farCover sub (triple_card xy.1 xz.1 yz.1) ind hi ml d
    simp only [mem_insert,mem_singleton] at mw
    rcases mw with rfl|rfl|rfl
    · exact absurd wi a'
    · exact absurd wi b'
    · exact ⟨wi,wk⟩
  by_cases d : i = j'
  · obtain ⟨k',mk⟩ := card_pos.mp (show 0 < (C.erase i).card by
      rw [card_erase_of_mem hi]; omega)
    subst j'
    exact e (all k' (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm).1
  · exact e (all j' mj d).2

theorem separateMiss (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z)
    (hi : i ∈ C) (a' : ¬G.adj x i) : G.adj y i :=
  h.separateAt (by omega) (h.missesSome n mz) mx my mz xy xz yz hi a'

theorem otherTypes (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    ∃ i ∈ G.nbr C x, ∃ j ∈ G.nbr C x, i ≠ j ∧ ¬G.adj y i ∧ ¬G.adj z j := by
  obtain ⟨i',mi,e⟩ := h.missesSome n my
  obtain ⟨j',mj,f⟩ := h.missesSome n mz
  have u' := h.separateMiss n my mx mz (G.compl.symm xy) yz xz mi e
  have v' := h.separateMiss n mz mx my (G.compl.symm xz) (G.compl.symm yz) xy mj f
  have r := h.separateMiss n my mz mx yz (G.compl.symm xy) (G.compl.symm xz) mi e
  exact ⟨i',mem_filter.mpr ⟨mi,u'⟩,j',mem_filter.mpr ⟨mj,v'⟩,
    (fun eq => f (eq ▸ r)),e,f⟩

end FarPair

end A404254Lean.Graph
