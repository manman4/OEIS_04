import A404254Lean.Term25.Parity
import A404254Lean.Supply

/-! Column bounds for partial row assignments, indexed by vertices.
Equal masks at different indices count separately. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H P I R : Vertices} {v x z lo hi : ℕ} {r : ℕ → Vertices}

noncomputable def used (r : ℕ → Vertices) (I : Vertices) (z : ℕ) :=
  (I.filter fun i => z ∈ r i).card

theorem used_step (m : x ∉ I) (r : ℕ → Vertices) (z : ℕ) :
    used r (insert x I) z = used r I z + if z ∈ r x then 1 else 0 := by
  unfold used
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => m (mem_filter.mp h).1)]
  simp

theorem used_add (dj : Disjoint I R) (r : ℕ → Vertices) (z : ℕ) :
    used r (I ∪ R) z = used r I z + used r R z := by
  unfold used
  rw [filter_union,card_union_of_disjoint (dj.mono (filter_subset ..) (filter_subset ..))]

theorem used_column (G : Graph) (H M : Vertices) (m : z ∈ M) :
    used (G.nbr M) H z = (G.nbr H z).card := by
  unfold used nbr
  congr 1
  ext i
  simp [m,show G.adj i z ↔ G.adj z i from flip]

theorem fixed_column (a : P ⊆ H) (i : G.indep P) (m : x ∈ P) :
    (G.nbr (H \ P) x).card = (G.nbr H x).card := by
  have e : G.nbr P x = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun _ j => i m (mem_filter.mp j).1 (mem_filter.mp j).2)
  have k := deg_split a G x
  rwa [e,card_empty,zero_add] at k

theorem residual_bound (dj : Disjoint I R) :
    (lo ≤ used r (I ∪ R) z ∧ used r (I ∪ R) z ≤ hi) ↔
    ((lo : ℤ) - used r I z ≤ (used r R z : ℤ) ∧
      (used r R z : ℤ) ≤ (hi : ℤ) - used r I z) := by
  rw [used_add dj]
  omega

theorem column_rules (dj : Disjoint I R)
    (l : lo ≤ used r (I ∪ R) z) (u : used r (I ∪ R) z ≤ hi) :
    used r I z ≤ hi ∧ lo ≤ used r I z + R.card ∧
      (used r I z = hi → ∀ i ∈ R, z ∉ r i) ∧
      (used r I z + R.card = lo → ∀ i ∈ R, z ∈ r i) := by
  rw [used_add dj] at l u
  have b : used r R z ≤ R.card := card_filter_le ..
  refine ⟨by omega,by omega,?_,?_⟩
  · intro e i m a
    have h : 0 < used r R z := card_pos.mpr ⟨i,mem_filter.mpr ⟨m,a⟩⟩
    omega
  intro e i m
  have eq := eq_of_subset_of_card_le (filter_subset (fun j => z ∈ r j) R)
    (show R.card ≤ used r R z by omega)
  exact (mem_filter.mp (show i ∈ R.filter (fun j => z ∈ r j) by rwa [eq])).2

theorem pool_rules {pool : Finset Vertices} (dj : Disjoint I R) (a : ∀ i ∈ R, r i ∈ pool)
    (l : lo ≤ used r (I ∪ R) z) (u : used r (I ∪ R) z ≤ hi) :
    (0 < R.card → pool.Nonempty) ∧
    ((∀ X ∈ pool, z ∉ X) → lo ≤ used r I z) ∧
    ((∀ X ∈ pool, z ∈ X) → used r I z + R.card ≤ hi) := by
  rw [used_add dj] at l u
  refine ⟨fun e => (card_pos.mp e).elim fun i m => ⟨_,a i m⟩,?_,?_⟩
  · intro e
    have h : used r R z = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun i m => e _ (a i (mem_filter.mp m).1) (mem_filter.mp m).2))
    omega
  intro e
  have h : used r R z = R.card := congrArg Finset.card (filter_true_of_mem
    (show ∀ i ∈ R, z ∈ r i from fun i m => e _ (a i m)))
  omega

theorem forced_bounds {A B : Vertices} (p : I ⊆ H) (a : A ⊆ G.nbr I x)
    (b : G.nbr I x ⊆ B) :
    A.card ≤ (G.nbr H x).card ∧ (G.nbr H x).card ≤ B.card + (H \ I).card := by
  have l := card_le_card a
  have u := card_le_card b
  have := card_le_card (G.nbr_subset (H \ I) x)
  have := deg_split p G x
  omega

end A404254Lean.Term25
