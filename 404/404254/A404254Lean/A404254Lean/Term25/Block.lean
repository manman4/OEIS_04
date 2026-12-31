import A404254Lean.Term25.Parts

/-! The two endpoint vertices and the large common non-neighbourhood. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s D E P Q : Vertices} {x y : ℕ}

structure Block (G : Graph) (s E D : Vertices) : Prop where
  bad : Bad G s
  sees : SeesTwo G s
  ends : E ⊆ s
  two : E.card = 2
  region : D ⊆ s
  sep : Disjoint E D
  thin : Thin G D
  large : 7 ≤ D.card
  join : ∀ P ∈ parts G D, G.indep (E ∪ P)

noncomputable def lost (G : Graph) (s E D : Vertices) :=
  (s \ (E ∪ D)).filter fun x => ∃ P ∈ parts G D, P.card = 2 ∧ Disjoint P (G.nbr D x)

namespace Block
variable (r : Block G s E D)
include r

theorem sees_ends (m : x ∈ lost G s E D) : E ⊆ G.nbr E x := by
  obtain ⟨o,P,p,c,d⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_sdiff.mp o
  have sub := (r.thin.data p).1
  have t := r.sees _ (union_subset r.ends (Subset.trans sub r.region))
    (by rw [card_union_of_disjoint (r.sep.mono_right sub),r.two,c]) (r.join P p) x a
    (fun i => b (union_subset_union (Subset.refl _) sub i))
  have l : G.nbr (E ∪ P) x ⊆ G.nbr E x := by
    intro i hi
    obtain ⟨m',e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_union.mp m').resolve_right
      (fun k => disjoint_left.mp d k (mem_filter.mpr ⟨sub k,e⟩)),e⟩
  exact (eq_of_subset_of_card_le (G.nbr_subset E x)
    (r.two.le.trans (t.trans (card_le_card l)))).ge

theorem no_hit (p : P ∈ parts G D) (q : Q ∈ parts G D)
    (d : Disjoint P (G.nbr D x) ∨ Disjoint Q (G.nbr D x)) :
    ¬G.hasEdge (G.nbr (E ∪ (P ∪ Q)) x) := by
  have sub {U V : Vertices} (a : U ∈ parts G D) (b : V ∈ parts G D)
      (t : Disjoint U (G.nbr D x)) : ¬G.hasEdge (G.nbr (E ∪ (U ∪ V)) x) := by
    have j : G.nbr (E ∪ (U ∪ V)) x ⊆ E ∪ V := by
      intro z hz
      obtain ⟨m,e⟩ := mem_filter.mp hz
      rcases mem_union.mp m with k|k
      · exact mem_union_left _ k
      exact mem_union_right _ ((mem_union.mp k).resolve_left fun i =>
        disjoint_left.mp t i (mem_filter.mpr ⟨(r.thin.data a).1 i,e⟩))
    exact fun ⟨_,i,_,k,e⟩ => r.join V b (j i) (j k) e
  rcases d with h|h
  · exact sub p q h
  rw [union_comm P Q]
  exact sub q p h

theorem clique : G.clique (lost G s E D) := by
  intro x hx y hy xy
  by_contra e
  obtain ⟨a,P,p,c,d⟩ := mem_filter.mp hx
  obtain ⟨b,R,w,f,g⟩ := mem_filter.mp hy
  obtain ⟨Q,q,k,l,t⟩ : ∃ Q ∈ parts G D, Q.card = 2 ∧ P ≠ Q ∧
      (Disjoint P (G.nbr D y) ∨ Disjoint Q (G.nbr D y)) := by
    by_cases eq : P = R
    · obtain ⟨Q,q,k,l⟩ := r.thin.other (free_sub r.region r.bad.free) r.large P
      exact ⟨Q,q,k,l,.inl (eq.symm ▸ g)⟩
    exact ⟨R,w,f,eq,.inr g⟩
  let U := E ∪ (P ∪ Q)
  have s' : U ⊆ E ∪ D := union_subset_union (Subset.refl _)
    (union_subset (r.thin.data p).1 (r.thin.data q).1)
  have n : U.card = 6 := by
    unfold U
    rw [card_union_of_disjoint (r.sep.mono_right
      (union_subset (r.thin.data p).1 (r.thin.data q).1)),
      card_union_of_disjoint (r.thin.apart p q l).1,r.two,c,k]
  have free : ¬G.tri U := by
    unfold U
    rw [← union_assoc]
    exact no_tri_union (r.join P p) (r.thin.data q).2.1
  have pair : ({x,y} : Vertices) ⊆ s \ (E ∪ D) := by simp [insert_subset_iff,a,b]
  have dj : Disjoint ({x,y} : Vertices) U := sdiff_disjoint.mono pair s'
  have hit := (r.bad.cross (Subset.trans pair sdiff_subset)
    (Subset.trans s' (union_subset r.ends r.region)) dj (by simp [xy,n])
    (fun ⟨_,i,_,j,_,_,h,_⟩ => indep_pair e i j h) free).resolve_right (no_strike (indep_pair e))
  obtain ⟨z,m,edge⟩ := hit
  rcases mem_insert.mp m with rfl|i
  · exact r.no_hit p q (.inl d) edge
  rw [mem_singleton.mp i] at edge
  exact r.no_hit p q t edge

theorem small : (lost G s E D).card ≤ 3 := by
  obtain ⟨z,m⟩ := card_pos.mp (show E.card > 0 by rw [r.two]; decide)
  have sub : lost G s E D ⊆ G.nbr s z := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
      G.symm (mem_filter.mp (r.sees_ends hi m)).2⟩
  exact Nat.le_of_lt_succ (nbr_free (r.ends m) r.bad.free _ sub r.clique)

end Block
end A404254Lean.Term25
