import A404254Lean.Term25.LastTriples
import A404254Lean.Term25.Weight

/-! Sorting and pruning in the branch where deletion of the center
leaves no independent four. Equal keys never identify vertices. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I J P : Vertices} {v x : ℕ}

def FullTriple (G : Graph) (M I : Vertices) (r : ℕ → Vertices) :=
  I.card = 3 ∧ RowSet G M I r ∧ (∀ w ∈ M, ∃ j ∈ I, w ∈ r j) ∧
  ∀ A ⊆ I, A.card = 2 → (omitted r A M).card ≤ 3

theorem full (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (k : I.card = 3) :
    FullTriple G (G.miss s v) I (G.nbr (G.miss s v)) := by
  obtain ⟨r,w,_⟩ := complete_triple b a n d f m u i k
  refine ⟨k,r,w,?_⟩
  intro A p c
  have h : 0 < (I \ A).card := by rw [card_sdiff_of_subset p,k,c]; decide
  obtain ⟨z,t⟩ := card_pos.mp h
  have l := (mem_sdiff.mp t).1
  have e : omitted (G.nbr (G.miss s v)) A (G.miss s v) ⊆ G.nbr (G.miss s v) z := by
    intro y j
    obtain ⟨q,g⟩ := mem_filter.mp j
    obtain ⟨x,bx,dx⟩ := w y q
    have out : x ∈ I \ A := mem_sdiff.mpr ⟨bx,fun o => g x o dx⟩
    have eq : x = z := card_le_one.mp (by rw [card_sdiff_of_subset p,k,c]) x out z t
    exact eq ▸ dx
  have dj := (partition G (mem_filter.mp m).1).2.1
  have avoid : ∀ y ∈ G.miss s v, y ∉ A :=
    fun _ j o => disjoint_left.mp dj (u (p o)) j
  have cl : G.clique (omitted (G.nbr (G.miss s v)) A (G.miss s v)) := by
    intro y j y' j' ne'
    by_contra bad
    have l₁ := (mem_filter.mp j).1
    have l₂ := (mem_filter.mp j').1
    have ind : G.indep (insert y (insert y' A)) := by
      apply indep_insert (indep_insert (indep_sub p i)
        (fun x o h => (mem_filter.mp j').2 x o (mem_filter.mpr ⟨l₂,G.symm h⟩)))
      intro x o h
      rcases mem_insert.mp o with rfl|o'
      · exact bad h
      exact (mem_filter.mp j).2 x o' (mem_filter.mpr ⟨l₁,G.symm h⟩)
    have cut : G.miss s v ⊆ s.erase v := fun _ j =>
      mem_erase.mpr ⟨(mem_filter.mp j).2.1,(mem_filter.mp j).1⟩
    have size := (others d n f m).1 _ (insert_subset (cut l₁) (insert_subset (cut l₂)
      (Subset.trans (Subset.trans p u) (link_sub ..)))) ind
    rw [card_insert_of_notMem (by simp [ne',avoid _ l₁]),
      card_insert_of_notMem (avoid _ l₂),c] at size
    omega
  exact Nat.le_of_lt_succ ((r.1 z l).2 _ e cl)

theorem live_last (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (h : x ∈ G.nbr s v) :
    ∃ I ⊆ G.nbr s v, x ∈ I ∧ FullTriple G (G.miss s v) I (G.nbr (G.miss s v)) := by
  obtain ⟨j,c⟩ := mem_filter.mp m
  obtain ⟨I,u,k,i,l⟩ := member_three (nbr_free j b.free) (hits_sub (G.nbr_subset ..) b.hits) c h
  exact ⟨I,u,l,full b a n d f m u i k⟩

theorem indexed_triple (key : ℕ → ℕ) (k : I.card = 3) (p : I ⊆ P) :
    ∃ x ∈ P, x ∈ I ∧ ∀ y ∈ I, y ∈ P ∧ key y ≤ key x := by
  obtain ⟨x,m,h⟩ := exists_max_image I key (card_pos.mp (by omega))
  exact ⟨x,p m,m,fun y j => ⟨p j,h y j⟩⟩

end A404254Lean.Term25
