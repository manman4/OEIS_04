import A404254Lean.Term25.Triples

/-! Independent fours avoiding the center. Their two parts are recovered
from actual rows, without assuming that every surviving row is realizable. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G T : Graph} {s I J Q P M : Vertices} {v x y z : ℕ}

theorem one_triangle (h : AtMostOne T M) (i : x ∈ M) (j : y ∈ M)
    (k : z ∈ M) (e : T.adj x y) (f : T.adj x z) (g : T.adj y z) :
    T.nbr (T.nbr M x) y = {z} := by
  have a := h x i y (mem_filter.mpr ⟨j,e⟩)
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_filter.mpr ⟨k,f⟩,g⟩)) (by simpa using a)).symm

theorem transversal (b : Bad G s) (a : SeesTwo G s) (d : Band G s)
    (n : s.card = 25) (m : v ∈ s) (q : Four G s Q) (o : v ∉ Q) :
    let D := G.miss s v
    Cap G.compl D 6 ∧ G.compl.clique (Q ∩ D) ∧
    ∀ U ⊆ D, U.card = 3 → G.compl.clique U → ¬Disjoint (Q ∩ D) U :=
  ⟨(b.family a n m).2 (fun _ h => (d _ h).1),
    clique_compl_iff.mpr (indep_sub inter_subset_left q.2.2),
    fun _ u k g => b.touch m u k (clique_compl_iff.mp g) q.1 q.2.1 q.2.2 o⟩

theorem split_away (_m : v ∈ s) (q : Four G s Q) (o : v ∉ Q) :
    Q ∩ G.nbr s v ∪ Q ∩ G.miss s v = Q := by
  ext z
  simp only [mem_union,mem_inter,nbr,miss,mem_filter]
  have h : z ∈ Q → z ∈ s := fun l => q.1 l
  have r : z ∈ Q → z ≠ v := fun l e => o (e ▸ l)
  tauto

theorem fixed_shape (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (n : (G.nbr s v).card = 12) (q : Four G s Q) :
    let H := G.nbr s v
    let D := G.miss s v
    let A := Q ∩ H
    let B := Q ∩ D
    RowSet G D A (G.nbr D) ∧ (∀ z ∈ A, Live G H D (G.nbr D) z) ∧
    G.indep B ∧ B ⊆ omitted (G.nbr D) A D ∧
    (A.card = 3 → B.card = 1 → omitted (G.nbr D) A D = B) := by
  have r := real_set b a m (inter_subset_right (s₁:=Q)) (indep_sub inter_subset_left q.2.2)
  have u : Q ∩ G.miss s v ⊆ omitted (G.nbr (G.miss s v)) (Q ∩ G.nbr s v) (G.miss s v) := by
    intro z j
    exact mem_filter.mpr ⟨(mem_inter.mp j).2,fun _ i e =>
      q.2.2 (mem_inter.mp i).1 (mem_inter.mp j).1 (mem_filter.mp e).2⟩
  refine ⟨r,fun _ i => live_row b a m n (mem_inter.mp i).2,
    indep_sub inter_subset_left q.2.2,u,?_⟩
  intro l k
  exact (eq_of_subset_of_card_le u (by rw [k]; exact r.2.triple _ (Subset.refl _) l)).symm

theorem fixed_links (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (q : Four G s Q) (o : v ∉ Q) (h : x ∈ G.nbr s v \ (Q ∩ G.nbr s v)) :
    let A := Q ∩ G.nbr s v
    let B := Q ∩ G.miss s v
    let D := G.miss s v
    FixedRow G D A (G.nbr D) (G.nbr A) x ∧
      2 ≤ (G.nbr D x ∩ B).card + (G.nbr A x).card := by
  obtain ⟨l,t⟩ := mem_sdiff.mp h
  refine ⟨real_fixed b a m inter_subset_right (indep_sub inter_subset_left q.2.2) l,?_⟩
  have w := a Q q.1 q.2.1 q.2.2 x (mem_filter.mp l).1 (fun i => t (mem_inter.mpr ⟨i,l⟩))
  have dj := (partition G m).2.1.mono (inter_subset_right (s₁:=Q)) (inter_subset_right (s₁:=Q))
  have e : G.nbr (G.miss s v) x ∩ (Q ∩ G.miss s v) = G.nbr (Q ∩ G.miss s v) x := by
    ext z
    simp only [mem_inter,nbr,mem_filter]
    tauto
  rw [e,add_comm,← card_union_of_disjoint (dj.mono (G.nbr_subset _ x) (G.nbr_subset _ x))]
  unfold nbr
  have split := split_away m q o
  unfold nbr at split
  rw [← filter_union,split]
  exact w

end A404254Lean.Term25
