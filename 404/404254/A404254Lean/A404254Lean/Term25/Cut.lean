import A404254Lean.Term25.Core
import A404254Lean.PairTests
import A404254Lean.CanExtend
import A404254Lean.BitCount

/-! Mixed triangles, and the two orientations of the cut at a center. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s t u p q : Vertices} {x y v : ℕ}

theorem partition (G : Graph) (hv : v ∈ s) :
    insert v (G.nbr s v ∪ G.miss s v) = s ∧
    Disjoint (G.nbr s v) (G.miss s v) ∧ v ∉ G.nbr s v ∪ G.miss s v ∧
    (G.nbr s v).card + (G.miss s v).card + 1 = s.card := by
  refine ⟨?_,disjoint_left.mpr ?_,?_,G.card_nbr_add_miss hv⟩
  · ext i
    simp only [mem_insert,mem_union,nbr,miss,mem_filter]
    by_cases e : i = v
    · simp [e,hv]
    · tauto
  · intro i h k
    exact (mem_filter.mp k).2.2 (mem_filter.mp h).2
  · exact fun h => (mem_union.mp h).elim (G.nbr_excludes s v)
      (miss_excludes (Subset.refl _))

def strikes (G : Graph) (p q : Vertices) := ∃ i ∈ p, G.hasEdge (G.nbr q i)

theorem mixed (a : ¬G.tri p) (b : ¬G.tri q) :
    G.tri (p ∪ q) ↔ strikes G p q ∨ strikes G q p := by
  have make {A B : Vertices} (h : strikes G A B) : G.tri (A ∪ B) := by
    obtain ⟨i,hi,j,hj,k,hk,e⟩ := h
    obtain ⟨jB,ij⟩ := mem_filter.mp hj
    obtain ⟨kB,ik⟩ := mem_filter.mp hk
    exact ⟨i,mem_union_left _ hi,j,mem_union_right _ jB,k,mem_union_right _ kB,ij,ik,e⟩
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj <;>
      rcases mem_union.mp hk with hk|hk
    · exact (a ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩).elim
    · exact .inr ⟨k,hk,i,mem_filter.mpr ⟨hi,G.symm ik⟩,j,mem_filter.mpr ⟨hj,G.symm jk⟩,ij⟩
    · exact .inr ⟨j,hj,i,mem_filter.mpr ⟨hi,G.symm ij⟩,k,mem_filter.mpr ⟨hk,jk⟩,ik⟩
    · exact .inl ⟨i,hi,j,mem_filter.mpr ⟨hj,ij⟩,k,mem_filter.mpr ⟨hk,ik⟩,jk⟩
    · exact .inr ⟨i,hi,j,mem_filter.mpr ⟨hj,ij⟩,k,mem_filter.mpr ⟨hk,ik⟩,jk⟩
    · exact .inl ⟨j,hj,i,mem_filter.mpr ⟨hi,G.symm ij⟩,k,mem_filter.mpr ⟨hk,jk⟩,ik⟩
    · exact .inl ⟨k,hk,i,mem_filter.mpr ⟨hi,G.symm ik⟩,j,mem_filter.mpr ⟨hj,G.symm jk⟩,ij⟩
    · exact (b ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩).elim
  · exact fun h => h.elim make (fun z => union_comm q p ▸ make z)

theorem no_strike (h : G.indep q) : ¬strikes G p q := by
  rintro ⟨i,_,j,hj,k,hk,e⟩
  exact h (mem_filter.mp hj).1 (mem_filter.mp hk).1 e

theorem Bad.cross (b : Bad G s) (a : p ⊆ s) (c : q ⊆ s)
    (d : Disjoint p q) (n : p.card + q.card = 8) (f : ¬G.tri p) (g : ¬G.tri q) :
    strikes G p q ∨ strikes G q p :=
  (mixed f g).mp (b.hits _ (union_subset a c) ((card_union_of_disjoint d).trans n))

theorem Bad.row_hit (b : Bad G s) (hv : v ∈ s) (a : p ⊆ G.nbr s v)
    (c : q ⊆ G.miss s v) (f : G.indep p) (g : ¬G.tri q) (n : p.card + q.card = 7) :
    strikes G p q := by
  have hp := Subset.trans a (G.nbr_subset s v)
  have hq := Subset.trans c (G.miss_subset s v)
  have dj := (partition G hv).2.1.mono a c
  have out : v ∉ p ∪ q := fun h => (partition G hv).2.2.1 (union_subset_union a c h)
  have t := b.hits _ (insert_subset hv (union_subset hp hq))
    (by rw [card_insert_of_notMem out,card_union_of_disjoint dj,n])
  have sub : G.nbr (p ∪ q) v ⊆ p := by
    intro x hx
    obtain ⟨u,e⟩ := mem_filter.mp hx
    exact (mem_union.mp u).resolve_right (fun z => (mem_filter.mp (c z)).2.2 e)
  have t' := (tri_insert_iff.mp t).resolve_right
    (fun ⟨_,i,_,j,e⟩ => f (sub i) (sub j) e)
  exact ((mixed (G:=G) (p:=p) (fun ⟨_,i,_,j,_,_,e,_⟩ => f i j e) g).mp t').resolve_right
    (no_strike f)

theorem Bad.pair_free (b : Bad G s) (hx : x ∈ s) (hy : y ∈ s) (a : t ⊆ s)
    (e : G.adj x y) : ¬G.tri (G.nbr t x ∩ G.nbr t y) :=
  (pair_clique (free_sub (insert_subset hx a) b.free)
    (free_sub (insert_subset hy a) b.free)).mp
      (free_sub (insert_subset hx (insert_subset hy a)) b.free) e

theorem Bad.row_free (b : Bad G s) (hx : x ∈ s) (a : t ⊆ s) :
    G.free (G.nbr t x) 4 :=
  free_sub (filter_subset_filter _ a) (nbr_free hx b.free)

theorem Bad.row7 (b : Bad G s) (hx : x ∈ s) (a : t ⊆ s) (out : x ∉ t)
    (c : t.card = 7) (tf : ¬G.tri t) : G.hasEdge (G.nbr t x) :=
  (tri_insert_iff.mp (b.hits _ (insert_subset hx a)
    (by rw [card_insert_of_notMem out,c]))).resolve_left tf

end A404254Lean.Term25
