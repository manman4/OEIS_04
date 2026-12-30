import A404254Lean.NoInnerTwelve
import A404254Lean.Support
import A404254Lean.CoveredTriple

/-! Partition at a nonedge. The part R consists of vertices seeing at
least one endpoint. The two endpoints are in neither C nor R. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

structure FarPair (G : Graph) (V C R : Vertices) (u v : ℕ) : Prop where
  size : V.card = 21
  free : G.free V 5
  hit : G.hits V 7
  left : u ∈ V
  right : v ∈ V
  off : G.compl.adj u v
  common : C = G.miss V u ∩ G.miss V v
  rest : R = V \ insert u (insert v C)

namespace FarPair
variable (h : G.FarPair V C R u v)
include h

theorem cmem (m : x ∈ C) : x ∈ V ∧ G.compl.adj u x ∧ G.compl.adj v x := by
  rw [h.common] at m
  obtain ⟨p',q'⟩ := mem_inter.mp m
  obtain ⟨a',b',c'⟩ := mem_filter.mp p'
  obtain ⟨_,d',e'⟩ := mem_filter.mp q'
  exact ⟨a',⟨b'.symm,c'⟩,⟨d'.symm,e'⟩⟩

theorem rmem (m : x ∈ R) : x ∈ V ∧ x ≠ u ∧ x ≠ v ∧ x ∉ C := by
  rw [h.rest] at m
  simpa only [mem_sdiff,mem_insert,not_or] using m

theorem farClique : G.clique C := by
  have a' := alpha_three h.free h.hit (by rw [h.size]; decide)
  have d := common_indep (no_independent_four.mp a') h.left h.right h.off
  apply indep_compl_iff.mp
  exact indep_sub (fun _ m => mem_inter.mpr
    ⟨mem_filter.mpr ⟨(h.cmem m).1,(h.cmem m).2.1⟩,
     mem_filter.mpr ⟨(h.cmem m).1,(h.cmem m).2.2⟩⟩) d

theorem farSize : C.card ≤ 4 :=
  Nat.le_of_lt_succ (h.free C (fun _ m => (h.cmem m).1) h.farClique)

theorem farRestSize : R.card + C.card = 19 := by
  have y' : v ∉ C := fun e => (h.cmem e).2.2.1 rfl
  have x' : u ∉ C := fun e => (h.cmem e).2.1.1 rfl
  have a' := card_sdiff_of_subset (insert_subset h.left (insert_subset h.right
    (show C ⊆ V from fun _ m => (h.cmem m).1)))
  rw [← h.rest,card_insert_of_notMem (by simp [h.off.1,x']),card_insert_of_notMem y',h.size] at a'
  have := h.farSize
  omega

theorem meetsEnd (m : x ∈ R) : G.adj x u ∨ G.adj x v := by
  obtain ⟨r,i',j',e⟩ := h.rmem m
  by_contra! w'
  apply e
  rw [h.common]
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨r,i',fun f => w'.1 (G.symm f)⟩,
    mem_filter.mpr ⟨r,j',fun f => w'.2 (G.symm f)⟩⟩

theorem restBound (m : x ∈ R) :
    R.card + (G.nbr C x).card ≤ (G.miss R x).card + 11 := by
  have sub : G.nbr R x ∪ G.nbr C x ⊆ G.nbr V x := by
    apply union_subset
    · exact fun _ t' => mem_filter.mpr ⟨(h.rmem (mem_filter.mp t').1).1,(mem_filter.mp t').2⟩
    · exact fun _ t' => mem_filter.mpr ⟨(h.cmem (mem_filter.mp t').1).1,(mem_filter.mp t').2⟩
  have dis : Disjoint (G.nbr R x) (G.nbr C x) :=
    disjoint_left.mpr fun _ r c => (h.rmem (mem_filter.mp r).1).2.2.2 (mem_filter.mp c).1
  have lt : G.nbr R x ∪ G.nbr C x ⊂ G.nbr V x := by
    refine ⟨sub,fun p' => ?_⟩
    rcases h.meetsEnd m with e|e
    · rcases mem_union.mp (p' (mem_filter.mpr ⟨h.left,e⟩)) with r|c
      · exact (h.rmem (mem_filter.mp r).1).2.1 rfl
      · exact (h.cmem (mem_filter.mp c).1).2.1.1 rfl
    · rcases mem_union.mp (p' (mem_filter.mpr ⟨h.right,e⟩)) with r|c
      · exact (h.rmem (mem_filter.mp r).1).2.2.1 rfl
      · exact (h.cmem (mem_filter.mp c).1).2.2.1 rfl
  have b' := card_lt_card lt
  rw [card_union_of_disjoint dis] at b'
  have e := G.card_nbr_add_miss m
  have d := degreeEleven h.size h.free h.hit x (h.rmem m).1
  omega

theorem farCover (m : T ⊆ R) (c : T.card = 3) (a' : G.indep T)
    (hi : i ∈ C) (hj : j ∈ C) (d : i ≠ j) :
    ∃ z ∈ T, G.adj z i ∧ G.adj z j := by
  obtain ⟨si,ui,vi⟩ := h.cmem hi
  obtain ⟨sj,uj,vj⟩ := h.cmem hj
  have u0 : u ∉ T := fun w' => (h.rmem (m w')).2.1 rfl
  have v0 : v ∉ T := fun w' => (h.rmem (m w')).2.2.1 rfl
  have i0 : i ∉ T := fun w' => (h.rmem (m w')).2.2.2 hi
  have j0 : j ∉ T := fun w' => (h.rmem (m w')).2.2.2 hj
  have r := h.hit _ (insert_subset h.left (insert_subset h.right (insert_subset si
    (insert_subset sj (show T ⊆ V from fun _ k' => (h.rmem (m k')).1))))) (by
      rw [card_insert_of_notMem (by simp [h.off.1,ui.1,uj.1,u0]),
          card_insert_of_notMem (by simp [vi.1,vj.1,v0]),
          card_insert_of_notMem (by simp [d,i0]),card_insert_of_notMem j0,c])
  obtain ⟨z',mz,b'⟩ := (center_covered a' (fun e => vi.2 e.1) h.off.2 ui.2 uj.2).mp r
  rcases b' with e|⟨e,⟨l,_⟩|⟨_,f⟩⟩
  · exact absurd e.1 vi.2
  · exact absurd l vj.2
  · exact ⟨z',mz,G.symm f,G.symm e⟩

end FarPair

end A404254Lean.Graph
