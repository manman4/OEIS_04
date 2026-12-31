import A404254Lean.Term25.CliqueRows

/-! The search may relax its first extension test. A genuine configuration
satisfies even the stronger requirement on every prefix, in every order. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s A J R : Vertices} {v x : ℕ}

theorem link_subsets (G : Graph) (R : Vertices) (x : ℕ) :
    G.nbr R x ∈ R.powerset ∧ (R.card = 1 → R.powerset.card = 2) ∧
      (R.card = 2 → R.powerset.card = 4) :=
  ⟨mem_powerset.mpr (G.nbr_subset ..),fun h => by rw [card_powerset,h]; decide,
    fun h => by rw [card_powerset,h]; decide⟩

theorem extensions (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (u : A ⊆ G.miss s v) (j : J ⊆ G.miss s v) (d : Disjoint A J)
    (k : J.card = 3) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.length = 3 ∧ Walk key (fun R x =>
      let D := insert x (A ∪ (J \ R))
      LocalRows G (G.nbr s v) D ∧ Bad G (insert v (G.nbr s v ∪ D)) ∧
        G.nbr (J \ R) x ∈ (J \ R).powerset ∧ x ∉ A ∪ (J \ R)) 0 J xs := by
  have keep : ∀ R ⊆ J, ∀ x ∈ R, (∀ y ∈ R, key x ≤ key y) →
      let D := insert x (A ∪ (J \ R))
      LocalRows G (G.nbr s v) D ∧ Bad G (insert v (G.nbr s v ∪ D)) ∧
        G.nbr (J \ R) x ∈ (J \ R).powerset ∧ x ∉ A ∪ (J \ R) := by
    intro R p x h _
    have sub : insert x (A ∪ (J \ R)) ⊆ G.miss s v := insert_subset (j (p h)) (union_subset u (Subset.trans sdiff_subset j))
    exact ⟨local_rows b a m sub,b.sub (insert_subset m (union_subset (G.nbr_subset ..)
      (Subset.trans sub (G.miss_subset ..)))),(link_subsets G _ x).1,
      fun e => (mem_union.mp e).elim (fun l => disjoint_left.mp d l (p h))
        (fun l => (mem_sdiff.mp l).2 h)⟩
  obtain ⟨xs,w⟩ := sorted_walk (k:=0) keep (Subset.refl _) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,w.order.2.2.1.trans k,w⟩

theorem missed_labels (a : SeesTwo G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (u : A ⊆ G.miss s v \ J)
    (k : A.card = 3) (g : G.clique A) (f : G.free (G.miss s v) 4) :
    (∀ y ∈ J, ∃! x, x ∈ A ∧ ¬G.adj x y) ∧ (∀ x ∈ A, ∃! y, y ∈ J ∧ ¬G.adj x y) := by
  obtain ⟨left,right⟩ := match_missing a m j n i u k g f
  constructor
  · intro y h
    obtain ⟨x,e⟩ := card_eq_one.mp (left y h)
    have eq (z : ℕ) : (z ∈ A ∧ ¬G.adj z y) ↔ z = x := by
      rw [← mem_singleton,← e]
      simp only [mem_sdiff,nbr,mem_filter,show G.adj z y ↔ G.adj y z from flip]
      tauto
    exact ⟨x,(eq x).mpr rfl,fun z r => (eq z).mp r⟩
  intro x h
  obtain ⟨y,e⟩ := card_eq_one.mp (right x h)
  have eq (z : ℕ) : (z ∈ J ∧ ¬G.adj x z) ↔ z = y := by
    rw [← mem_singleton,← e]
    simp only [mem_sdiff,nbr,mem_filter]
    tauto
  exact ⟨y,(eq y).mpr rfl,fun z r => (eq z).mp r⟩

/-- Tree-size and intermediate-success counters need not agree. This
equivalence only applies to searches whose coverage has been established. -/
theorem terminal_only {α : Type} (valid : α → Prop) (nodesA nodesB : ℕ)
    (finalA finalB : Finset α)
    (left : ∀ x, x ∈ finalA ↔ valid x) (right : ∀ x, x ∈ finalB ↔ valid x) :
    (finalA.card = 0 ↔ finalB.card = 0) ∧
    ((nodesA,finalA.card).2 = 0 ↔ ¬∃ x, valid x) ∧
    ((nodesB,finalB.card).2 = 0 ↔ ¬∃ x, valid x) := by
  have p : finalA = finalB := by ext x; rw [left,right]
  have w : finalA.card = 0 ↔ ¬∃ x, valid x := by
    simp only [card_eq_zero,eq_empty_iff_forall_notMem,left,not_exists]
  exact ⟨by rw [p],w,p ▸ w⟩

end A404254Lean.Term25
