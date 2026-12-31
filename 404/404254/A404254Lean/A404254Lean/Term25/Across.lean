import A404254Lean.Term25.High
import A404254Lean.Supply

/-! If M is K4-free, each triangle disjoint from an independent triple
has exactly the six cross edges of the complement of a perfect matching. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s A J : Vertices} {v : ℕ}

theorem bound_eq (f : ℕ → ℕ) (n : A.card = 3)
    (h : ∀ i ∈ A, f i ≤ 2) (l : 6 ≤ ∑ i ∈ A, f i) : ∀ i ∈ A, f i = 2 := by
  intro i m
  have t := sum_bound (s:=A.erase i) f 2 (fun j p => h j (mem_erase.mp p).2)
  rw [card_erase_of_mem m,n] at t
  rw [← sum_erase_add _ _ m] at l
  have := h i m
  omega

theorem match_missing (a : SeesTwo G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (u : A ⊆ G.miss s v \ J)
    (k : A.card = 3) (g : G.clique A) (f : G.free (G.miss s v) 4) :
    (∀ y ∈ J, (A \ G.nbr A y).card = 1) ∧
    (∀ x ∈ A, (J \ G.nbr J x).card = 1) := by
  have lower (x) (p : x ∈ A) : 2 ≤ (G.nbr J x).card :=
    sees_triple a m j n i (mem_sdiff.mp (u p)).1 (mem_sdiff.mp (u p)).2
  have upper (y) (p : y ∈ J) : (G.nbr A y).card ≤ 2 := by
    have t : G.nbr A y ⊆ G.nbr (G.miss s v) y :=
      filter_subset_filter _ (Subset.trans u sdiff_subset)
    exact Nat.le_of_lt_succ (nbr_free (j p) f _ t (clique_sub (G.nbr_subset ..) g))
  have l := cost_floor lower
  rw [k,cross_sum] at l
  have h := sum_bound (s:=J) (fun y => (G.nbr A y).card) 2 upper
  rw [n,cross_sum] at h
  constructor
  · intro y p
    have eq : (G.nbr A y).card = 2 := bound_eq (fun z => (G.nbr A z).card) n upper l y p
    rw [card_sdiff_of_subset (G.nbr_subset ..),k,eq]
  intro x p
  have t := cost_floor (G:=G) (H:=J) (u:=A.erase x)
    (fun z mz => lower z (mem_erase.mp mz).2)
  rw [card_erase_of_mem p,k] at t
  rw [← sum_erase_add _ _ p] at h
  have := lower x p
  rw [card_sdiff_of_subset (G.nbr_subset ..),n]
  omega

end A404254Lean.Term25
