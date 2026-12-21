import A401266Lean.ThreeSplits
import A401266Lean.IncidenceIso

/-! Reverse maximum-degree deletion for the two sides. The matching is allowed to leave points unmatched. No degree test on the new point is needed. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SideLayers
open RowSearch

def cap : ℕ → ℕ
  | 7 => 1
  | 8 => 3
  | 9 => 5
  | 10 => 8
  | 11 => 12
  | _ => 0

theorem step {n : ℕ} (lo : 7 ≤ n) (hi : n ≤ 11) :
    cap (n-1) = cap n * (n-3) / n := by
  have : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

inductive Built : Points → Family → Prop
  | empty {S : Points} (size : S.card = 6) : Built S ∅
  | add {S : Points} {B M : Family} {z : ℕ} (prev : Built S B) (fresh : z ∉ S)
      (budget : B.card + M.card ≤ cap (S.card+1))
      (feasible : Feasible (unused B S) (targets S B 6) M) :
      Built (insert z S) (restore B M z)

theorem generate (h : System V H) (ha : alpha V H ≤ 6)
    (lo : 6 ≤ V.card) (hi : V.card ≤ 11) (hc : H.card ≤ cap V.card) :
    Built V H := by
  induction n : V.card using Nat.strong_induction_on generalizing V H with
  | h n ih =>
    by_cases he : V.card = 6
    · rw [he] at hc
      have zero : H.card ≤ 0 := hc
      rw [card_eq_zero.mp (by omega : H.card = 0)]
      exact .empty he
    obtain ⟨x,hx,hm⟩ := exists_max_image V (degree H) (card_pos.mp (by omega))
    have hc' := h.delete_max hc hx hm
    rw [← step (by omega) hi] at hc'
    have es := card_erase_of_mem hx
    have prev := ih (V.card-1) (by omega) (h.restrictTo (V.erase x))
      ((alpha_restrict_le (erase_subset _ _)).trans ha) (by omega) (by omega) (by rwa [es]) es
    have eq : (V.erase x).card + 1 = V.card := by omega
    have res := Built.add prev (notMem_erase x V)
      (by rw [eq,h.row_degree,h.erase_count]; exact hc)
      (h.link_feasible ha (erase_subset _ _) (mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩))
    rwa [insert_erase hx,h.recover] at res

end SideLayers

end A401266Lean
