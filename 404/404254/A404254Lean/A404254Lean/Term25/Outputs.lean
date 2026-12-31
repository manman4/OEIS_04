import A404254Lean.Term25.Terminals
import A404254Lean.Term25.HighLeaf
import A404254Lean.Term25.PatternOutput

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

def SevenOutput (c : Catalogues) :=
  ∀ (G : Graph) (H D : Vertices), HighLeaf c G H D → D.card = 7 →
  ∀ C ⊆ D, C.card = 4 → G.clique C →
  ∀ x ∈ D \ C, 2 ≤ (G.nbr C x).card → ∀ y ∈ (D \ C).erase x, 1 ≤ (G.nbr C y).card →
    False

def SixOutput (c : Catalogues) :=
  ∀ (G : Graph) (H A J : Vertices), HighLeaf c G H (A ∪ J) →
  Disjoint A J → A.card = 3 → G.clique A → J.card = 3 → G.indep J →
  (∀ y ∈ J, (A \ G.nbr A y).card = 1) →
  (∀ x ∈ A, (J \ G.nbr J x).card = 1) →
  (∀ x ∈ A, G.alphaLE (H \ G.nbr H x) 2) → False

def DirectOutput := ∀ (G : Graph) (H M : Vertices), Frame G H M → G.alphaLE M 2 →
  ∀ I ⊆ H, ∀ J ⊆ H, I.card = 3 → J.card = 3 → Disjoint I J →
    G.indep I → G.indep J → RowSet G M I (G.nbr M) → RowSet G M J (G.nbr M) →
    weight G M (I ∪ J) + 24 ≤ G.supply M M 13 →
    ∃ key, NoRun key (ChecksAt G H M) (Step G H M) (H \ (I ∪ J))

def AvoidOutput := ∀ (G : Graph) (H M : Vertices), Frame G H M → ¬G.alphaLE M 2 →
  ∀ I J, AvoidStart G H M I J → ∃ key, NoRun key (ChecksAt G H M) (Step G H M) (H \ I)

def LastOutput := ∀ G H M I J x, LastStart G H M I J x →
  ∃ key, ByWeight G H M key ∧
    NoRun key (LastNode G H M) (WeightedStep G H M) (H \ (I ∪ J))

theorem direct_output (o : DirectOutput) : DirectEmpty := by
  intro G H M w a I p J q i j d g h r t b _
  obtain ⟨key,e⟩ := o G H M w a I p J q i j d g h r t b
  exact e.reject (w.retained sdiff_subset key)

theorem avoid_output (o : AvoidOutput) : AvoidEmpty := by
  intro G H M w a I J t _
  obtain ⟨key,e⟩ := o G H M w a I J t
  exact e.reject (w.retained sdiff_subset key)

theorem last_output (o : LastOutput) : LastEmpty := by
  intro G H M I J x s
  obtain ⟨key,d,e⟩ := o G H M I J x s
  exact ⟨key,d,fun _ _ walk => e.reject (s.retained walk)⟩


end A404254Lean.Term25
