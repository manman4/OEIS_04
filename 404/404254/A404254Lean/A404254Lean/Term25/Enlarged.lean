import A404254Lean.Term25.Gaps
import A404254Lean.Term25.Maximal
import A404254Lean.Term25.Low

/-! Enlarging the rows of an independent set preserves the tests below.
This is only a filter. Adjacency and degree tests must use the original rows. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s M I P J : Vertices} {v : ℕ} {r t : ℕ → Vertices}

noncomputable def omitted (r : ℕ → Vertices) (P M : Vertices) :=
  M.filter fun z => ∀ i ∈ P, z ∉ r i

structure Necessary (G : Graph) (M I : Vertices) (r : ℕ → Vertices) : Prop where
  meet : ∀ i ∈ I, ∀ J ⊆ M, J.card = 3 → G.indep J → (J ∩ r i).Nonempty
  cover : ∀ P ⊆ I, ∀ Q ⊆ M, P.card + Q.card = 7 → ¬G.tri Q → ∃ i ∈ P, G.hasEdge (Q ∩ r i)
  pairs : ∀ P ⊆ I, P.card = 2 → Thin G (omitted r P M)
  triple : ∀ P ⊆ I, P.card = 3 → (omitted r P M).card ≤ 1
  touch : ∀ P ⊆ I, ∀ W ⊆ omitted r P M, P.card + W.card = 4 → G.indep W →
    ∀ J ⊆ M, J.card = 3 → G.indep J → ¬Disjoint W J

theorem Necessary.mono (h : Necessary G M I r) (l : ∀ i ∈ I, r i ⊆ t i) :
    Necessary G M I t := by
  have less {P : Vertices} (p : P ⊆ I) : omitted t P M ⊆ omitted r P M := by
    intro z m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,fun i k e => b i k (l i (p k) e)⟩
  constructor
  · intro i m J j n a
    exact (h.meet i m J j n a).mono (inter_subset_inter (Subset.refl _) (l _ m))
  · intro P p Q q n a
    obtain ⟨i,m,x,u,y,w,e⟩ := h.cover P p Q q n a
    have sub := inter_subset_inter (Subset.refl Q) (l i (p m))
    exact ⟨i,m,x,sub u,y,sub w,e⟩
  · intro P p c z m
    exact (card_le_card (filter_subset_filter _ (less p))).trans (h.pairs _ p c z (less p m))
  · exact fun _ p c => (card_le_card (less p)).trans (h.triple _ p c)
  · exact fun _ p _ q => h.touch _ p _ (Subset.trans q (less p))

theorem omitted_rows (G : Graph) (P M : Vertices) :
    omitted (G.nbr M) P M = gaps G P M := by
  ext z
  simp only [omitted,gaps,nbr,mem_filter]
  by_cases e : z ∈ M <;> simp [e]

theorem necessary_rows (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) :
    Necessary G (G.miss s v) I (G.nbr (G.miss s v)) := by
  constructor
  · intro x h J j n f
    rw [← G.nbr_inter j x]
    exact a.row_meets m j n f (u h)
  · intro P p Q q n g
    obtain ⟨x,r,e⟩ := b.row_hit m (Subset.trans p u) q (indep_sub p i) g n
    exact ⟨x,r,by rwa [← G.nbr_inter q x]⟩
  · intro P p c
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp c
    have l := p (show x ∈ ({x,y} : Vertices) by simp)
    have w := p (show y ∈ ({x,y} : Vertices) by simp)
    rw [omitted_rows]
    exact (gap_pair b a m (u l) (u w) d (i l w)).1
  · intro P p c
    rw [omitted_rows]
    have sub := Subset.trans p u
    apply le_trans _ (a.single (Subset.trans sub (G.nbr_subset s v)) (indep_sub p i) c)
    apply card_le_card
    intro z h
    obtain ⟨r,e⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(mem_filter.mp r).1,fun k => disjoint_left.mp (partition G m).2.1
      (sub k) r,?_⟩
    rintro ⟨x,l⟩
    exact e x (mem_filter.mp l).1 (G.symm (mem_filter.mp l).2)
  · intro P p W w n j J t d l
    rw [omitted_rows] at w
    exact gap_four b m (Subset.trans p u) (indep_sub p i) w j n t d l

theorem maximal_rows (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) :
    ∃ r, (∀ x ∈ I, G.nbr (G.miss s v) x ⊆ r x ∧ MaxRow G (G.miss s v) (r x)) ∧
      Necessary G (G.miss s v) I r := by
  have ex (x : ℕ) : ∃ U, x ∈ I →
      G.nbr (G.miss s v) x ⊆ U ∧ MaxRow G (G.miss s v) U := by
    by_cases h : x ∈ I
    · obtain ⟨U,p⟩ := enlarge (G.nbr_subset _ x)
        (b.row_free (mem_filter.mp (u h)).1 (G.miss_subset s v))
      exact ⟨U,fun _ => p⟩
    exact ⟨∅,fun z => (h z).elim⟩
  choose r k using ex
  exact ⟨r,k,(necessary_rows b a m u i).mono (fun x t => (k x t).1)⟩

theorem low_screen (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25) (m : v ∈ s)
    (l : 9 ≤ (G.nbr s v).card) (h : (G.nbr s v).card ≤ 11) :
    let M := G.miss s v
    ∃ I ⊆ G.nbr s v, I.card = 3 ∧ G.indep I ∧ Necessary G M I (G.nbr M) ∧
      ∃ r, (∀ i ∈ I, MaxRow G M (r i)) ∧ Necessary G M I r := by
  obtain ⟨_,I,u,c,i⟩ := b.low_start n m l h
  obtain ⟨r,p,q⟩ := maximal_rows b a m u i
  exact ⟨I,u,c,i,necessary_rows b a m u i,r,fun x k => (p x k).2,q⟩

end A404254Lean.Term25
