import A401266Lean.TenExcluded

/-! For a fixed core, matching options depend only on the remaining support. The edge table for the three modes needs 53, 52 and 52 positions respectively. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace TenModel
variable {e : ℕ → ℕ}
namespace Names
variable (n : Names H X D e) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include n
include s h hv hc

theorem edge_count (out : d ∈ X \ D) (cy : (restrict H Y).card = 8) (floor14 : Min14 V H) :
    let T := coreSet a b Y D
    ((unused (restrict H T) T).filter fun p => (p ∩ Y).Nonempty).card =
      if c ∈ D then 52 else 53 := by
  obtain ⟨sz,ct,_⟩ := s.fifteen_stats h hv hc n.block n.sum_five cy floor14
  have cnt := (h.restrictTo (coreSet a b Y D)).pair_count
  rw [sz,ct,show Nat.choose 15 2 = 105 by decide] at cnt
  have balance := card_filter_add_card_filter_not
    (s := unused (restrict H (coreSet a b Y D)) (coreSet a b Y D))
    (fun p : Points => (p ∩ Y).Nonempty)
  rw [s.excluded h hv hc n.block out] at balance
  have neq : ({a,b} : Points) ≠ {b,c} := by
    intro eq
    have m : c ∈ ({a,b} : Points) := by rw [eq]; simp
    exact (mem_sdiff.mp (s.left_sub (s.ends (show c ∈ ({c,d} : Points) by simp)))).2 m
  split at balance
  · next m =>
    rw [card_eq_two.mpr ⟨_,_,neq,rfl⟩] at balance
    rw [if_pos m]; omega
  · next m =>
    rw [card_singleton] at balance
    rw [if_neg m]; omega

omit hv hc in
theorem actual_option (ha : alpha V H ≤ 8) (hx : x ∈ X \ D)
    {pick : Points → ℕ} (choice : ∀ W : Points, W.Nonempty → pick W ∈ W) :
    let T := coreSet a b Y D
    let S := T.filter (fun z => z ∈ neighbors H V x ∧ ¬ ∃ p ∈ row H (X \ D) z, x ∈ p)
    LabelStep.option T Y (restrict H T) S (row H T x) ∧
      SideLayers.Trace pick true ((unused (restrict H T) T).filter fun p => (p ∩ Y).Nonempty)
        S (row H T x).card (row H T x) := by
  let T := coreSet a b Y D
  have o : Oriented V H a b c d X Y := Or.inl s
  have out : x ∈ V \ T := by unfold T; rw [o.outside]; exact hx
  have m := h.row_pairs (mem_sdiff.mp out).2
  have eq := s.fifteen_support (D := D) h hx
  obtain ⟨fe,trace⟩ := s.fifteen_matching h ha n.block hx choice
  refine ⟨⟨?_,eq.symm,fe⟩,trace⟩
  rw [eq]
  exact ⟨fun p hp _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩,m.size,m.sep⟩

end Names
end TenModel

end A401266Lean
