import A404254Lean.Term25.Enlarged
import A404254Lean.Term25.Filters
import A404254Lean.Term25.Ordered

/-! Tests on one or two rows added to an independent block of fixed vertices.
The mask and the link set are separate. Their indices are vertex labels. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s M I J U : Vertices} {v x y : ℕ}

def RowSet (G : Graph) (M U : Vertices) (r : ℕ → Vertices) :=
  (∀ x ∈ U, r x ⊆ M ∧ G.free (r x) 4) ∧ Necessary G M U r

theorem real_set (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : U ⊆ G.nbr s v) (i : G.indep U) :
    RowSet G (G.miss s v) U (G.nbr (G.miss s v)) :=
  ⟨fun _ l => ⟨G.nbr_subset ..,b.row_free (mem_filter.mp (p l)).1 (G.miss_subset ..)⟩,
    necessary_rows b a m p i⟩

def FixedRow (G : Graph) (M I : Vertices) (r t : ℕ → Vertices) (x : ℕ) :=
  t x ⊆ I ∧ RowSet G M {x} r ∧
  (∀ z ∈ t x, ¬G.tri (r x ∩ r z)) ∧
  ∀ P ⊆ I \ t x, P.card ≤ 2 → RowSet G M (insert x P) r

theorem real_fixed (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s) (p : I ⊆ G.nbr s v)
    (i : G.indep I) (h : x ∈ G.nbr s v) :
    FixedRow G (G.miss s v) I (G.nbr (G.miss s v)) (G.nbr I) x := by
  refine ⟨G.nbr_subset ..,real_set b a m (singleton_subset_iff.mpr h) (indep_single G x),
    ?_,?_⟩
  · intro z l
    obtain ⟨j,e⟩ := mem_filter.mp l
    exact b.pair_free (mem_filter.mp h).1 (mem_filter.mp (p j)).1 (G.miss_subset ..) e
  intro P q _
  have u : P ⊆ I := Subset.trans q sdiff_subset
  exact real_set b a m (insert_subset h (Subset.trans u p)) (indep_insert (indep_sub u i)
    (fun z l e => (mem_sdiff.mp (q l)).2 (mem_filter.mpr ⟨u l,e⟩)))

def CanJoin (G : Graph) (r t : ℕ → Vertices) (x y : ℕ) :=
  ¬G.tri (r x ∩ r y) ∧ ∀ z ∈ t x ∩ t y, G.indep (r x ∩ r y ∩ r z)

def CanSeparate (G : Graph) (M I : Vertices) (r t : ℕ → Vertices) (x y : ℕ) :=
  (I \ (t x ∪ t y)).card ≤ 1 ∧ RowSet G M {x,y} r ∧
  ∀ z ∈ I \ (t x ∪ t y), RowSet G M {z,x,y} r

theorem real_join (b : Bad G s) (p : I ⊆ s) (u : M ⊆ s)
    (h : x ∈ s) (k : y ∈ s) (e : G.adj x y) :
    CanJoin G (G.nbr M) (G.nbr I) x y := by
  refine ⟨b.pair_free h k u e,?_⟩
  intro z l
  obtain ⟨j,f⟩ := mem_inter.mp l
  exact b.triangle_common u h k (p (mem_filter.mp j).1) e (mem_filter.mp j).2 (mem_filter.mp f).2

theorem real_separate (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (no : G.alphaLE (G.nbr s v) 3) (p : I ⊆ G.nbr s v) (i : G.indep I)
    (h : x ∈ G.nbr s v \ I) (k : y ∈ G.nbr s v \ I) (d : x ≠ y) (e : ¬G.adj x y) :
    CanSeparate G (G.miss s v) I (G.nbr (G.miss s v)) (G.nbr I) x y := by
  obtain ⟨hx,ox⟩ := mem_sdiff.mp h
  obtain ⟨hy,oy⟩ := mem_sdiff.mp k
  let P := I \ (G.nbr I x ∪ G.nbr I y)
  have l : P ⊆ I := sdiff_subset
  have q : G.indep (insert y P) := indep_insert (indep_sub l i)
    (fun z j g => (mem_sdiff.mp j).2 (mem_union_right _ (mem_filter.mpr ⟨l j,g⟩)))
  have w : G.indep (insert x (insert y P)) := by
    apply indep_insert q
    intro z j g
    rcases mem_insert.mp j with rfl|z'
    · exact e g
    exact (mem_sdiff.mp z').2 (mem_union_left _ (mem_filter.mpr ⟨l z',g⟩))
  have sub := insert_subset hx (insert_subset hy (Subset.trans l p))
  have size := no _ sub w
  have nx : x ∉ insert y P := fun j => (mem_insert.mp j).elim d (fun r => ox (l r))
  have ny : y ∉ P := fun j => oy (l j)
  rw [card_insert_of_notMem nx,card_insert_of_notMem ny] at size
  refine ⟨show P.card ≤ 1 by omega,
    real_set b a m (insert_subset hx (singleton_subset_iff.mpr hy)) (indep_pair e),?_⟩
  intro z j
  have sub' : ({z,x,y} : Vertices) ⊆ insert x (insert y P) := by
    simp [insert_subset_iff,show z ∈ P from j]
  exact real_set b a m (Subset.trans sub' sub) (indep_sub sub' w)

theorem pick_six (n : s.card = 25) (m : v ∈ s) (c : (G.miss s v).card = 13)
    (u : I ⊆ G.nbr s v) (k : I.card = 3) : ∃ R ⊆ G.nbr s v \ I, R.card = 6 := by
  have := G.card_nbr_add_miss m
  exact exists_subset_card_eq (by rw [card_sdiff_of_subset u]; omega)

end A404254Lean.Term25
