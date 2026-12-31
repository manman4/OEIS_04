import A404254Lean.Term25.Links
import A404254Lean.Term25.Family

/-! The search for six more vertices in the 13-point outside branch.
An actual completion supplies the still unchosen candidates at every step. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s S R I : Vertices} {v z x : ℕ}

theorem link_budget (cap : Cap G s 14) (m : v ∈ s) (p : I ⊆ G.nbr s v)
    (u : S ⊆ G.nbr s v) (q : R ⊆ S) (j : z ∈ I) :
    used (G.nbr I) (S \ R) z + used (G.nbr I) R z +
      (G.nbr (G.miss s v) z).card ≤ 13 := by
  have h := cap z (mem_filter.mp (p j)).1
  have d := degree_cut m G z
  rw [if_pos (G.symm (mem_filter.mp (p j)).2)] at d
  have l := deg_split u G z
  have dj : Disjoint (S \ R) R := disjoint_left.mpr (fun _ e => (mem_sdiff.mp e).2)
  rw [← used_add dj,sdiff_union_of_subset q,used_column G S I j]
  omega

def LowPass (G : Graph) (M I S : Vertices) (r t : ℕ → Vertices) (R : Vertices) (x : ℕ) :=
  FixedRow G M I r t x ∧ (t x).Nonempty ∧
  (∀ y ∈ S \ R, CanJoin G r t y x ∨ CanSeparate G M I r t y x) ∧
  ∀ z ∈ I, let left := 13 - (r z).card - used t (S \ R) z
           (z ∈ t x → 1 ≤ left) ∧ ((∀ i ∈ R, z ∈ t i) → R.card ≤ left)

theorem low_pass (b : Bad G s) (a : SeesTwo G s) (cap : Cap G s 14) (m : v ∈ s)
    (no : G.alphaLE (G.nbr s v) 3) (p : I ⊆ G.nbr s v) (i : G.indep I) (n : I.card = 3)
    (u : S ⊆ G.nbr s v \ I) (q : R ⊆ S) (j : x ∈ R) :
    LowPass G (G.miss s v) I S (G.nbr (G.miss s v)) (G.nbr I) R x := by
  obtain ⟨h,o⟩ := mem_sdiff.mp (u (q j))
  refine ⟨real_fixed b a m p i h,at_least_one no h p i n o,?_,?_⟩
  · intro y l
    obtain ⟨w,f⟩ := mem_sdiff.mp l
    by_cases e : G.adj y x
    · exact .inl (real_join b (Subset.trans p (G.nbr_subset ..)) (G.miss_subset ..)
        (mem_filter.mp (mem_sdiff.mp (u w)).1).1 (mem_filter.mp h).1 e)
    exact .inr (real_separate b a m no p i (u w) (u (q j)) (fun eq => f (eq.symm ▸ j)) e)
  intro z k
  dsimp only
  have t := link_budget cap m p (Subset.trans u sdiff_subset) q k
  constructor
  · intro f
    have l : 0 < used (G.nbr I) R z := card_pos.mpr ⟨x,mem_filter.mpr ⟨j,f⟩⟩
    omega
  intro f
  have l : used (G.nbr I) R z = R.card := congrArg Finset.card (filter_true_of_mem f)
  omega

theorem six_steps (b : Bad G s) (a : SeesTwo G s) (cap : Cap G s 14) (m : v ∈ s)
    (no : G.alphaLE (G.nbr s v) 3) (p : I ⊆ G.nbr s v) (i : G.indep I) (n : I.card = 3)
    (u : S ⊆ G.nbr s v \ I) (k : S.card = 6) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.length = 6 ∧ Walk key
      (LowPass G (G.miss s v) I S (G.nbr (G.miss s v)) (G.nbr I)) 0 S xs := by
  obtain ⟨xs,w⟩ := sorted_walk (key:=key) (k:=0)
    (fun _ q _ j _ => low_pass b a cap m no p i n u q j) (Subset.refl S) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,w.order.2.2.1.trans k,w⟩


/-- Exclusions supplied by the finite tests on the outside graph.
Row indices are arbitrary distinct labels. Only their incidences matter. -/
structure LowTests (G : Graph) (M : Vertices) : Prop where
  sparse : G.alphaLE M 2 → M.card = 13 → PairScreen G M
  large : ¬G.alphaLE M 2 → 14 ≤ M.card → ∀ I : Vertices, I.card = 3 →
    ∀ r, (∀ i ∈ I, MaxRow G M (r i)) → ¬Necessary G M I r
  small : ¬G.alphaLE M 2 → M.card = 13 → ∀ I S : Vertices, I.card = 3 →
    S.card = 6 → Disjoint S I → ∀ r t, RowSet G M I r →
      ∃ key, ∀ xs : List ℕ, xs.length = 6 → ¬Walk key (LowPass G M I S r t) 0 S xs

def OutsideTests := ∀ G : Graph, ∀ M : Vertices, Family G.compl M →
  G.hits M 7 → 13 ≤ M.card → M.card ≤ 15 → LowTests G M

theorem Bad.degree_twelve (b : Bad G s) (a : SeesTwo G s) (cap : Cap G s 14)
    (n : s.card = 25) (empty : EmptySixteen) (check : OutsideTests) (m : v ∈ s) :
    12 ≤ (G.nbr s v).card := by
  by_contra! small
  have l := (b.minimum a n empty m).2
  have h : (G.nbr s v).card ≤ 11 := by omega
  obtain ⟨⟨lo,hi⟩,_⟩ := b.low_start n m l h
  have test := check G _ (b.family a n m).1 (b.outside m) lo hi
  by_cases na : G.alphaLE (G.miss s v) 2
  · exact b.no_sparse_side n m h na (test.sparse na)
  obtain ⟨I,p,k,i,_,r,w,d⟩ := low_screen b a n m l h
  by_cases c : (G.miss s v).card = 13
  · obtain ⟨J,j,f,g⟩ := not_not.mp (mt alpha_iff.mpr na)
    obtain ⟨S,u,q⟩ := pick_six n m c p k
    have dj : Disjoint S I := disjoint_left.mpr (fun _ e => (mem_sdiff.mp (u e)).2)
    obtain ⟨key,dead⟩ := test.small na c I S k q dj _ (G.nbr I) (real_set b a m p i)
    obtain ⟨xs,t,e⟩ := six_steps b a cap m (b.no_four_neighbors m j f g) p i k u q key
    exact dead xs t e
  exact test.large na (by omega) I k r w d

end A404254Lean.Term25
