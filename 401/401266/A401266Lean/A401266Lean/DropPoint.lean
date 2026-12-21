import A401266Lean.SplitRows

/-! Drop one outside point to account for the single unit of shortfall or the single unlabelled pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem drop_point {S L : Family} {W : Points}
    (m : PairsOn W L)
    (cap : ∀ x ∈ W, (row H T x).card ≤ 7)
    (one : (∑ x ∈ W, shortfall H T x) + S.card = 1)
    (sub : S ⊆ L) :
    ∃ x ∈ W, (∀ y ∈ W.erase x, (row H T y).card = 7) ∧ ∀ p ∈ S, x ∈ p := by
  have full (y : ℕ) (hy : y ∈ W) (zero : shortfall H T y = 0) : (row H T y).card = 7 := by
    unfold shortfall at zero
    have := cap y hy
    omega
  by_cases hs : S.card = 0
  · obtain ⟨x,hx,hf⟩ := unique_shortfall (V := W) (f := shortfall H T) (by omega)
    refine ⟨x,hx,fun y hy => full y (mem_erase.mp hy).2 (hf y (mem_erase.mp hy).2
      (mem_erase.mp hy).1),?_⟩
    simp [card_eq_zero.mp hs]
  · obtain ⟨p,hp⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have mem := sub (show p ∈ S by rw [hp]; simp)
    obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2 by decide).trans_eq (m.size _ mem).symm)
    have zero : (∑ y ∈ W, shortfall H T y) = 0 := by omega
    refine ⟨x,m.sub _ mem hx,fun y hy => full y (mem_erase.mp hy).2
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero y (mem_erase.mp hy).2),?_⟩
    simp [hp,hx]

end A401266Lean
