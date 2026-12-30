import A404254Lean.Volumes
import A404254Lean.DegreeBudget

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

noncomputable def supply (G : Graph) (s H : Vertices) (d : ℕ) :=
  ∑ i ∈ H, (d - (G.nbr s i).card)

theorem sum_compare {f g : ℕ → ℕ} (a : ∀ i ∈ u, f i ≤ g i) :
    (∑ i ∈ u, f i) ≤ ∑ i ∈ u, g i := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact Nat.add_le_add (a x (mem_insert_self ..)) (ih fun i hi => a i (mem_insert_of_mem hi))

theorem capacity (a : G.degreeLE t d) (b : s ⊆ t) (c : H ⊆ s) :
    (∑ j ∈ t \ s, (G.nbr H j).card) ≤ G.supply s H d := by
  rw [cross_sum]
  apply sum_compare
  intro i m
  have := a i (b (c m))
  have := deg_split b G i
  omega

theorem cost_floor (a : ∀ i ∈ u, k ≤ (G.nbr H i).card) :
    k * u.card ≤ ∑ i ∈ u, (G.nbr H i).card := by
  have h := sum_compare (f:=fun _ => k) (g:=fun i => (G.nbr H i).card) a
  rw [sum_const] at h
  rw [mul_comm]
  exact h

theorem outer_budget (a : G.degreeLE t d) (b : s ⊆ t) (c : H ⊆ s)
    (l : ∀ i ∈ t \ s, k ≤ (G.nbr H i).card) :
    k * (t \ s).card ≤ G.supply s H d :=
  (cost_floor l).trans (capacity a b c)

theorem inner_budget (a : G.degreeLE t d) (b : s ⊆ t) (c : H ⊆ s)
    (l : ∀ i ∈ t \ s, k ≤ (G.nbr H i).card) (m : y ∈ t \ s) :
    k * ((t \ s).card - 1) + (G.nbr H y).card ≤ G.supply s H d := by
  have r := cost_floor (G:=G) (H:=H) (u:=(t \ s).erase y)
    (fun i h => l i (mem_erase.mp h).2)
  rw [card_erase_of_mem m] at r
  apply le_trans (Nat.add_le_add_right r _)
  rw [sum_erase_add _ _ m]
  exact capacity a b c

theorem outer_break {w : ℕ} (a : G.degreeLE t d) (b : s ⊆ t) (c : H ⊆ s)
    (l : ∀ i ∈ t \ s, w ≤ (G.nbr H i).card) (e : k ≤ w)
    (over : G.supply s H d < k * (t \ s).card) : False :=
  over.not_ge ((Nat.mul_le_mul_right _ e).trans (outer_budget a b c l))

theorem inner_break {w : ℕ} (a : G.degreeLE t d) (b : s ⊆ t) (c : H ⊆ s)
    (l : ∀ i ∈ t \ s, k ≤ (G.nbr H i).card) (m : y ∈ t \ s)
    (e : w ≤ (G.nbr H y).card)
    (over : G.supply s H d < k * ((t \ s).card - 1) + w) : False :=
  over.not_ge ((Nat.add_le_add_left e _).trans (inner_budget a b c l m))

theorem pinned_weight (G : Graph) (c : H ⊆ s) (x : ℕ) :
    (G.nbr s x ∩ H).card = (G.nbr H x).card := by
  have r : G.nbr s x ∩ H = G.nbr H x := by
    ext i
    by_cases m : i ∈ H
    · simp [nbr,m,c m]
    · simp [nbr,m]
  rw [r]

theorem budget_example :
    [4,4,5].sum = 13 ∧ 4 * 3 ≤ 13 ∧ 4 * (3 - 1) + 5 ≤ 13 ∧ 13 < 4 + 2 * 5 := by
  decide

end A404254Lean.Graph
