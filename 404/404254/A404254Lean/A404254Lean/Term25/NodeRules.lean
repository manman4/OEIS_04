import A404254Lean.Term25.SideRun

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {G : Graph} {H M R I J : Vertices} {z : ℕ}

def Window (r : ℕ → Vertices) (D R : Vertices) (z lo hi : ℕ) :=
  let u := used r (D \ R) z
  u ≤ hi ∧ lo ≤ u + R.card ∧
  (u = hi → ∀ i ∈ R, z ∉ r i) ∧ (u + R.card = lo → ∀ i ∈ R, z ∈ r i) ∧
  ∀ P : Finset Vertices, (∀ i ∈ R, r i ∈ P) →
    (0 < R.card → P.Nonempty) ∧ ((∀ X ∈ P, z ∉ X) → lo ≤ u) ∧
    ((∀ X ∈ P, z ∈ X) → u + R.card ≤ hi)

theorem window_of_total {r : ℕ → Vertices} {D : Vertices} {lo hi : ℕ}
    (p : R ⊆ D) (l : lo ≤ used r D z) (u : used r D z ≤ hi) : Window r D R z lo hi := by
  have d : Disjoint (D \ R) R := sdiff_disjoint
  rw [← sdiff_union_of_subset p] at l u
  obtain ⟨a,b,c,e⟩ := column_rules d l u
  exact ⟨a,b,c,e,fun _ h => pool_rules d h l u⟩

theorem ordinary_window (w : Frame G H M) (p : R ⊆ H) (h : z ∈ M) :
    Window (G.nbr M) H R z (12 - (G.nbr M z).card) (13 - (G.nbr M z).card) := by
  obtain ⟨l,u⟩ := w.cols z h
  exact window_of_total p (by omega) (by omega)

theorem fixed_window (w : Frame G H M) (q : I ⊆ H) (a : G.indep I)
    (p : R ⊆ H \ I) (h : z ∈ I) :
    Window (G.nbr I) (H \ I) R z (11 - (G.nbr M z).card)
      (min 7 (12 - (G.nbr M z).card)) := by
  obtain ⟨_,l,u⟩ := w.rows z (q h)
  have b := w.inside.bound z (q h)
  apply window_of_total p <;> rw [used_column G _ _ h,fixed_column q a h] <;> omega

def ChecksAt (G : Graph) (H M R : Vertices) :=
  (∀ z ∈ M, Window (G.nbr M) H R z (12 - (G.nbr M z).card) (13 - (G.nbr M z).card)) ∧
  (∀ I ⊆ H, G.indep I → R ⊆ H \ I → ∀ z ∈ I,
    Window (G.nbr I) (H \ I) R z (11 - (G.nbr M z).card) (min 7 (12 - (G.nbr M z).card))) ∧
  (∀ i ∈ H, ∀ L U : Vertices, L ⊆ G.nbr (H \ R) i → G.nbr (H \ R) i ⊆ U →
    L.card ≤ min 7 (12 - (G.nbr M i).card) ∧ 11 ≤ U.card + R.card + (G.nbr M i).card) ∧
  ∀ i ∈ H, ∀ j ∈ H, ∀ k ∈ H, G.adj i j → G.adj i k → G.adj j k →
    G.indep (G.nbr M i ∩ G.nbr M j ∩ G.nbr M k) ∧
    ∀ l ∈ H, G.adj i l → G.adj j l → ¬G.adj k l

theorem Frame.checks (w : Frame G H M) (p : R ⊆ H) : ChecksAt G H M R := by
  refine ⟨fun _ h => ordinary_window w p h,fun _ q a r _ j => fixed_window w q a r j,?_,?_⟩
  · intro i j L U l u
    obtain ⟨_,lo,hi⟩ := w.rows i j
    have b := w.inside.bound i j
    obtain ⟨e,f⟩ := forced_bounds (show H \ R ⊆ H from sdiff_subset) l u
    have t : H \ (H \ R) = R := by
      ext v
      have : v ∈ R → v ∈ H := fun a => p a
      simp only [mem_sdiff]
      tauto
    rw [t] at f
    omega
  intro i a j b k c e f g
  exact ⟨w.triangle i a j b k c e f g,fun l d h u v =>
    triangle_link w.inside.free a ⟨j,mem_filter.mpr ⟨b,e⟩,k,mem_filter.mpr ⟨c,f⟩,
      l,mem_filter.mpr ⟨d,h⟩,g,u,v⟩⟩

end A404254Lean.Term25
