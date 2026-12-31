import A404254Lean.Term25.NodeRules
import A404254Lean.Term25.BranchRun

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {G : Graph} {H M I J R : Vertices} {x : ℕ}

def LastNode (G : Graph) (H M R : Vertices) :=
  ChecksAt G H M R ∧
  (∀ P N : ℕ → ℕ → Prop,
    (∀ i ∈ H, ∀ j ∈ H, P i j → G.adj i j) →
    (∀ i ∈ H, ∀ j ∈ H, N i j → j ≠ i ∧ ¬G.adj i j) →
    ∀ i ∈ H, (marked P (H \ R) i).card ≤ 12 - (G.nbr M i).card ∧
      (marked N (H \ R) i).card < (G.nbr M i).card) ∧
  (∀ A ⊆ H \ R, G.indep A → A.card ≤ 3 ∧ (A.card = 3 → FullTriple G M A (G.nbr M)))

theorem LastStart.checks (s : LastStart G H M I J x) (p : R ⊆ H) : LastNode G H M R := by
  refine ⟨s.frame.checks p,?_,?_⟩
  · intro P N f g i m
    have r := (s.regular _ m).1
    have c := G.card_nbr_add_miss m
    have k := s.frame.size
    have a : marked P (H \ R) i ⊆ G.nbr H i := by
      intro j h
      obtain ⟨u,t⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_sdiff.mp u).1,f _ m _ (mem_sdiff.mp u).1 t⟩
    have b : marked N (H \ R) i ⊆ G.miss H i := by
      intro j h
      obtain ⟨u,t⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_sdiff.mp u).1,g _ m _ (mem_sdiff.mp u).1 t⟩
    have := card_le_card a
    have := card_le_card b
    omega
  intro A h a
  have t : A ⊆ H := Subset.trans h sdiff_subset
  exact ⟨s.noFour A (Subset.trans t subset_union_left) a,s.triples A t a⟩

/-- Coverage in every pool containing the actual initial rows. The caller
may choose a larger relaxed pool. Neither direction assumes that a terminal
path in that pool completes to a graph. -/
def Retained (key : ℕ → ℕ) (node : Vertices → Prop) (step : Vertices → ℕ → Prop)
    (R : Vertices) :=
  ∀ (P : Vertices) (ok : ℕ → ℕ → Prop) (trim : CutAt),
    (∀ i ∈ R, key i ∈ P) →
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ok (key i) (key j)) →
    (∀ Q ⊆ R, node Q → ∀ i ∈ Q, trim Q (key i)) →
    ∃ xs : List ℕ, xs.length = R.card ∧ BranchRun key ok trim node step P R xs

theorem keep_run {key : ℕ → ℕ} {node : Vertices → Prop} {step : Vertices → ℕ → Prop}
    {xs : List ℕ} (w : Walk key step 0 R xs) (c : ∀ Q ⊆ R, node Q) :
    Retained key node step R :=
  fun _ _ _ init pair cut => ⟨xs,w.order.2.2.1,w.survives (Subset.refl _) c cut pair init⟩

theorem Frame.retained (w : Frame G H M) (p : R ⊆ H) (key : ℕ → ℕ) :
    Retained key (ChecksAt G H M) (Step G H M) R := by
  obtain ⟨_,_,path⟩ := w.scan p key
  exact keep_run path (fun _ q => w.checks (Subset.trans q p))

theorem LastStart.retained (s : LastStart G H M I J x)
    {key : ℕ → ℕ} {xs : List ℕ}
    (w : Walk key (WeightedStep G H M) 0 (H \ (I ∪ J)) xs) :
    Retained key (LastNode G H M) (WeightedStep G H M) (H \ (I ∪ J)) :=
  keep_run w (fun _ q => s.checks (Subset.trans q sdiff_subset))


end A404254Lean.Term25
