import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Edges are unordered two-element subsets. Values on other sets have no role. -/
namespace A403799
open Finset

abbrev Coloring (n k : ℕ) := Finset (Fin n) → Fin k
variable {n k : ℕ}
abbrev edges (s : Finset (Fin n)) := s.powersetCard 2

def Valid (c : Coloring n k) : Prop :=
  ∀ s : Finset (Fin n), s.card = 4 → 5 ≤ ((edges s).image c).card

def Feasible (n k : ℕ) : Prop := ∃ c : Coloring n k, Valid c

theorem palette_mono (h : Feasible n k) {l : ℕ} (hkl : k ≤ l) : Feasible n l := by
  obtain ⟨c, hc⟩ := h
  let i : Fin k ↪ Fin l := Fin.castLEEmb hkl
  refine ⟨i ∘ c, fun s hs => ?_⟩
  rw [← image_image, card_image_of_injective _ i.injective]
  exact hc s hs

theorem some_palette (n : ℕ) : ∃ k, Feasible n k := by
  let f := Fintype.equivFin (Finset (Fin n))
  refine ⟨_, f, fun s hs => ?_⟩
  rw [card_image_of_injective _ f.injective, edges, card_powersetCard, hs]
  decide

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Nat.find (some_palette n)

theorem le_iff : a n ≤ k ↔ Feasible n k := by
  classical
  exact ⟨fun h => palette_mono (Nat.find_spec (some_palette n)) h,
    fun h => Nat.find_min' (some_palette n) h⟩

theorem exact_value (lo : ¬ Feasible n k) (hi : Feasible n (k+1)) : a n = k+1 := by
  have h := le_iff.mpr hi
  have h' : ¬ a n ≤ k := mt le_iff.mp lo
  omega

theorem four_bound (hn : 4 ≤ n) (h : Feasible n k) : 5 ≤ k := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show 4 ≤ (univ : Finset (Fin n)).card by simpa)
  exact (hc s hs).trans (by simpa using card_le_univ ((edges s).image c))

end A403799
