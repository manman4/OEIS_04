import A404254Lean.Mask
import A404254Lean.Keys
import A404254Lean.Supply

/-! Bounds for table indices and for the two fresh vertex labels. -/
namespace A404254Lean.Mask
open Finset
open scoped Classical
variable {n x d : ℕ}

theorem word_bound (a : n ≤ 21) (h : x < 2^n) :
    x < 2^31 ∧ ∀ i ∈ bits n x, i < 21 ∧ 2^i < 2^31 := by
  refine ⟨h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro i e
  have b := (bit_mem.mp e).1
  exact ⟨by omega,Nat.pow_lt_pow_right (by decide) (by omega)⟩

theorem table_bound (a : d ≤ 12) (h : x ≤ 2^d-1) (y : ℕ) :
    x < 4096 ∧ x &&& y < 4096 ∧ x &&& (x-1) < 4096 ∧
    (∀ i ∈ bits d x, i < 12 ∧ i < 18) := by
  have p : 2^d ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) a
  have u : x < 4096 := by omega
  refine ⟨u,Nat.and_le_left.trans_lt u,Nat.and_le_left.trans_lt u,?_⟩
  intro i e
  have := (bit_mem.mp e).1
  omega

theorem pair_slots (a : d ≤ 12) (b : d ≤ n) (c : n < 17) (e : n ≠ 16) :
    n ≤ 15 ∧ n < n+1 ∧ n+1 < 17 ∧ 17 < (18 : ℕ) ∧
    (∀ i < d, i < n ∧ i < 13) ∧ 2^(n+1) < 2^17 := by
  exact ⟨by omega,by omega,by omega,by decide,by intros; omega,
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

theorem next_labels (a : n ≤ 12) (G : Graph) {v : ℕ} (h : v ∈ range (n+1)) :
    v < 13 ∧ G.label (range (n+1)) v < 2^64 := by
  have u : (range (n+1)).card ≤ 13 := by simp; omega
  have p := G.card_nbr_add_miss h
  have b : (G.nbr (range (n+1)) v).card ≤ 12 := by omega
  refine ⟨(mem_range.mp h).trans_le (by omega),?_⟩
  unfold Graph.label
  have t : (∑ i ∈ G.nbr (range (n+1)) v, 2 ^ (4 * (G.nbr (range (n+1)) i).card)) ≤
      (G.nbr (range (n+1)) v).card * 2^48 := by
    refine le_trans (b := ∑ _i ∈ G.nbr (range (n+1)) v, (2:ℕ)^48) (Graph.sum_compare ?_) (by simp)
    intro i e
    have := G.card_nbr_add_miss (G.nbr_subset _ _ e)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end A404254Lean.Mask
