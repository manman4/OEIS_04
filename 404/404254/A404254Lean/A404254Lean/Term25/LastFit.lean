import A404254Lean.Term25.LastPool
import A404254Lean.Term25.Participation

/-! Forced nonedges can only select a subset of the true nonneighbors. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I J P : Vertices} {v x : ℕ}

theorem fit_block (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (h : x ∈ G.nbr s v)
    (p : P ⊆ I) (e : P ⊆ G.miss (G.nbr s v) x) :
    P.card ≤ 2 ∧ (P.card = 2 →
      FullTriple G (G.miss s v) (insert x P) (G.nbr (G.miss s v))) := by
  have l : x ∉ P := miss_excludes e
  have k := miss_indep_extend e (indep_sub p i)
  have t := insert_subset h (Subset.trans p u)
  have r := (others d n f m).1 _ (Subset.trans t (link_sub ..)) k
  rw [card_insert_of_notMem l] at r
  exact ⟨by omega,fun j => full b a n d f m t k (by rw [card_insert_of_notMem l,j])⟩

def FitsAll (G : Graph) (M I : Vertices) (x : ℕ) :=
  (∀ y ∈ I, Fits G M (G.nbr M) x y) ∧
  ∀ P ⊆ I, (∀ y ∈ P, G.tri (G.nbr M x ∩ G.nbr M y)) →
    P.card ≤ 2 ∧ (P.card = 2 → FullTriple G M (insert x P) (G.nbr M))

theorem fits_all (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (h : x ∈ G.nbr s v) (o : x ∉ I) :
    FitsAll G (G.miss s v) I x := by
  have j := (mem_filter.mp m).1
  refine ⟨fun _ l => fits_row b a j h (u l),?_⟩
  intro P p e
  apply fit_block b a n d f m u i h p
  intro y r
  exact mem_filter.mpr ⟨u (p r),fun eq => o (eq ▸ p r),
    fun w => b.pair_free (mem_filter.mp h).1 (mem_filter.mp (u (p r))).1
      (G.miss_subset ..) w (e y r)⟩

theorem both_blocks (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (p : J ⊆ G.nbr s v) (j : G.indep J)
    (dj : Disjoint I J) :
    let H := G.nbr s v
    let M := G.miss s v
    (∀ x ∈ J, FitsAll G M I x) ∧ (∀ x ∈ I, FitsAll G M J x) ∧
      ∀ x ∈ H \ (I ∪ J), FitsAll G M I x ∧ FitsAll G M J x := by
  refine ⟨fun _ t => fits_all b a n d f m u i (p t) (fun e => disjoint_left.mp dj e t),
    fun _ t => fits_all b a n d f m p j (u t) (fun e => disjoint_left.mp dj t e),?_⟩
  intro x h
  obtain ⟨r,o⟩ := mem_sdiff.mp h
  exact ⟨fits_all b a n d f m u i r (fun e => o (mem_union_left _ e)),
    fits_all b a n d f m p j r (fun e => o (mem_union_right _ e))⟩

theorem no_shared_fourth (n : s.card = 25) (d : Band G s) (f : Unavoidable G s)
    (m : v ∈ lowSet G s) (u : I ⊆ G.nbr s v) (i : G.indep I) (k : I.card = 3)
    (h : x ∈ G.nbr s v) (l : I ⊆ G.miss (G.nbr s v) x) : False := by
  have e := (others d n f m).1 _ (Subset.trans (insert_subset h u) (link_sub ..))
    (miss_indep_extend l i)
  rw [card_insert_of_notMem (miss_excludes l),k] at e
  omega

end A404254Lean.Term25
