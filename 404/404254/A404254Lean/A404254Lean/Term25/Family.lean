import A404254Lean.Term25.CommonBound

/-! Complement family of the non-neighbours. Only the empty level is external. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G T : Graph} {s u : Vertices} {x v : ℕ}

def Cap (T : Graph) (s : Vertices) (k : ℕ) := ∀ i ∈ s, (T.nbr s i).card ≤ k
def AtMostOne (T : Graph) (s : Vertices) :=
  ∀ i ∈ s, ∀ j ∈ T.nbr s i, (T.nbr (T.nbr s i) j).card ≤ 1

structure Family (T : Graph) (s : Vertices) : Prop where
  alpha : T.alphaLE s 4
  one : AtMostOne T s
  cap : Cap T s 7

theorem Family.sub (h : Family T s) (a : u ⊆ s) : Family T u := by
  refine ⟨alpha_sub a h.alpha,?_,?_⟩
  · intro i m j p
    have l : T.nbr u i ⊆ T.nbr s i := filter_subset_filter _ a
    exact (card_le_card (filter_subset_filter _ l)).trans (h.one i (a m) j (l p))
  exact fun i m => (card_le_card (filter_subset_filter _ a)).trans (h.cap i (a m))

theorem direct (n : s.card ≤ 8) :
    Family T s ↔ (∀ u ⊆ s, u.card = 5 → T.hasEdge u) ∧
      ∀ i ∈ s, ∀ j ∈ T.nbr s i, (T.nbr s i ∩ T.nbr s j).card ≤ 1 := by
  have eq (i j) : T.nbr (T.nbr s i) j = T.nbr s i ∩ T.nbr s j :=
    T.nbr_inter (T.nbr_subset s i) j
  constructor
  · intro h
    refine ⟨fun U a c => Classical.byContradiction (fun e =>
      alpha_iff.mp h.alpha ⟨U,a,c,indep_no_edge.mpr e⟩),?_⟩
    intro i m j p
    rw [← eq]
    exact h.one i m j p
  rintro ⟨f,g⟩
  refine ⟨alpha_iff.mpr ?_,?_,?_⟩
  · rintro ⟨U,a,c,e⟩
    exact indep_no_edge.mp e (f U a c)
  · intro i m j p
    rw [eq]
    exact g i m j p
  intro i m
  have := T.card_nbr_add_miss m
  omega

theorem triangle_free (a : T.alphaLE s 4) (h : ¬T.tri s) :
    Family T s ∧ Cap T s 4 := by
  have c : Cap T s 4 := fun i m => a _ (T.nbr_subset ..) (indep_nbr h m)
  refine ⟨⟨a,?_,fun i m => (c i m).trans (by decide)⟩,c⟩
  intro i m j p
  have e : T.nbr (T.nbr s i) j = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun _ k => indep_nbr h m p (mem_filter.mp k).1 (mem_filter.mp k).2)
  simp [e]

theorem comp_miss (G : Graph) (s : Vertices) (x : ℕ) : G.compl.nbr s x = G.miss s x := by
  ext i
  simp only [nbr,miss,mem_filter]
  change (i ∈ s ∧ x ≠ i ∧ ¬G.adj x i) ↔ _
  rw [ne_comm]

theorem comp_region (G : Graph) (s : Vertices) (v x : ℕ) :
    G.compl.nbr (G.miss s v) x = G.miss s v ∩ G.miss s x := by
  rw [comp_miss]
  ext i
  constructor
  · intro h
    obtain ⟨m,t⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨m,mem_filter.mpr ⟨(mem_filter.mp m).1,t⟩⟩
  exact fun h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩

theorem Bad.family (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (m : v ∈ s) : Family G.compl (G.miss s v) ∧
    ((∀ z ∈ s, 12 ≤ (G.nbr s z).card) → Cap G.compl (G.miss s v) 6) := by
  refine ⟨⟨compl_alpha (free_sub (G.miss_subset ..) b.free),?_,?_⟩,?_⟩
  · intro x p y h
    rw [comp_region] at h ⊢
    rw [comp_miss]
    obtain ⟨u,t,w⟩ := mem_filter.mp p
    exact a.matching m u (Ne.symm t) w h
  · intro x p
    rw [comp_region]
    exact (common_bound b a n m p).1
  intro d x p
  rw [comp_region]
  exact (common_bound b a n m p).2 d

def EmptySixteen := ∀ (T : Graph) (u : Vertices), u.card = 16 → ¬Family T u

theorem Bad.minimum (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (empty : EmptySixteen) (m : v ∈ s) : (G.miss s v).card ≤ 15 ∧ 9 ≤ (G.nbr s v).card := by
  have c : (G.miss s v).card < 16 := by
    by_contra! h
    obtain ⟨u,t,k⟩ := exists_subset_card_eq h
    exact empty _ _ k ((b.family a n m).1.sub t)
  have := G.card_nbr_add_miss m
  omega

end A404254Lean.Term25
