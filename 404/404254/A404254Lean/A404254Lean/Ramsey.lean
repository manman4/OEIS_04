import A404254Lean.Small
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The three Ramsey upper bounds used by the neighborhood arguments. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t : Vertices} {v : ℕ}

theorem degree_sum (G : Graph) (s : Vertices) :
    ∃ m : ℕ, (∑ v ∈ s, (G.nbr s v).card) = m + m := by
  let f := fun i j : ℕ => if i < j ∧ G.adj i j then 1 else (0 : ℕ)
  have row (i : ℕ) :
      (G.nbr s i).card = (∑ j ∈ s, f i j) + ∑ j ∈ s, f j i := by
    rw [nbr,card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j; simp [G.loop]
    · simp [h,not_lt.mpr h.le,show G.adj j i ↔ G.adj i j from flip]
  refine ⟨∑ i ∈ s, ∑ j ∈ s, f i j, ?_⟩
  simp_rw [row]
  rw [sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem nbr_subset (G : Graph) (s : Vertices) (v : ℕ) : G.nbr s v ⊆ s :=
  filter_subset _ _
theorem miss_subset (G : Graph) (s : Vertices) (v : ℕ) : G.miss s v ⊆ s :=
  filter_subset _ _

theorem miss_alpha {k : ℕ} (ha : G.alphaLE s (k+1)) (hv : v ∈ s) :
    G.alphaLE (G.miss s v) k := by
  intro t ht it
  have h := ha _ (insert_subset hv (Subset.trans ht (G.miss_subset s v))) (miss_indep_extend ht it)
  rw [card_insert_of_notMem (miss_excludes ht)] at h
  omega

theorem tri_free_bound_two (h : ¬G.tri s) (a : G.alphaLE s 2) : s.card ≤ 5 := by
  by_contra! n
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < s.card)
  have d := a _ (G.nbr_subset s v) (indep_nbr h hv)
  have m := G.card_nbr_add_miss hv
  have hm : G.free (G.miss s v) 3 :=
    free_sub (G.miss_subset s v) (free_three_iff.mpr h)
  obtain ⟨i,hi,j,hj,ij,e⟩ := exists_nonedge hm (by omega)
  have b := miss_alpha (k:=1) a hv _ (insert_subset hi (singleton_subset_iff.mpr hj)) (indep_pair e)
  simp [ij] at b

theorem tri_free_bound_three (h : ¬G.tri s) (a : G.alphaLE s 3) : s.card ≤ 8 := by
  by_contra! n
  have reg (v : ℕ) (hv : v ∈ s) : (G.nbr s v).card = 3 ∧ s.card = 9 := by
    have d := a _ (G.nbr_subset s v) (indep_nbr h hv)
    have m := G.card_nbr_add_miss hv
    have u := tri_free_bound_two (G:=G) (s:=G.miss s v)
      (fun b => h (tri_mono (G.miss_subset s v) b)) (miss_alpha a hv)
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨m,hm⟩ := G.degree_sum s
  rw [sum_congr rfl (fun i hi => (reg i hi).1),sum_const,(reg v hv).2] at hm
  change 27 = m + m at hm
  omega

theorem tri_free_bound_four (h : ¬G.tri s) (a : G.alphaLE s 4) : s.card ≤ 13 := by
  by_contra! n
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < s.card)
  have d := a _ (G.nbr_subset s v) (indep_nbr h hv)
  have m := G.card_nbr_add_miss hv
  have u := tri_free_bound_three (G:=G) (s:=G.miss s v)
    (fun b => h (tri_mono (G.miss_subset s v) b)) (miss_alpha a hv)
  omega

theorem alpha_iff {k : ℕ} :
    G.alphaLE s k ↔ ¬∃ u ⊆ s, u.card = k+1 ∧ G.indep u := by
  constructor
  · rintro a ⟨u,hu,e,i⟩
    have := a _ hu i
    omega
  · intro h u hu i
    by_contra! e
    obtain ⟨t,ht,ct⟩ := exists_subset_card_eq (show k+1 ≤ u.card from e)
    exact h ⟨t,Subset.trans ht hu,ct,indep_sub ht i⟩

theorem compl_free {k : ℕ} (a : G.alphaLE s k) : G.compl.free s (k+1) :=
  fun _ ht c => Nat.lt_succ_of_le (a _ ht (clique_compl_iff.mp c))

theorem compl_alpha {k : ℕ} (a : G.free s (k+1)) : G.compl.alphaLE s k :=
  fun _ ht i => Nat.le_of_lt_succ (a _ ht (indep_compl_iff.mp i))

theorem ramsey_nine (a : G.free s 4) (hs : 9 ≤ s.card) :
    ∃ t ⊆ s, t.card = 3 ∧ G.indep t := by
  by_contra e
  have := tri_free_bound_three (free_three_iff.mp (compl_free (k:=2) (alpha_iff.mpr e)))
    (compl_alpha a)
  omega

theorem ramsey_fourteen (a : G.free s 5) (hs : 14 ≤ s.card) :
    ∃ t ⊆ s, t.card = 3 ∧ G.indep t := by
  by_contra e
  have := tri_free_bound_four (free_three_iff.mp (compl_free (k:=2) (alpha_iff.mpr e)))
    (compl_alpha a)
  omega

theorem alpha_three (a : G.free s 5) (h : G.hits s 7) (hs : 18 ≤ s.card) :
    G.alphaLE s 3 := by
  apply alpha_iff.mpr
  rintro ⟨u,hu,cu,i⟩
  obtain ⟨t,ht,ct,j⟩ := ramsey_fourteen (free_sub (sdiff_subset (s:=s) (t:=u)) a)
    (by rw [card_sdiff_of_subset hu]; omega)
  have b := union_bound (Subset.trans ht sdiff_subset) hu (disjoint_of_subset_left ht sdiff_disjoint) j i
  have := hits_iff.mp h
  omega

end A404254Lean.Graph
