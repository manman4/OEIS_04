import A401266Lean.SideRepresentatives

/-! The two labelled restrictions survive their respective generation and local tests for arbitrary separate numberings. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {X Y W : Points}
namespace SideLayers

theorem options {M : Family} (h : RowSearch.Feasible (unused H V) (targets V H 6) M)
    {n : ℕ} (budget : H.card + M.card ≤ n) :
    Visit (unused H V) V (n - H.card) M := by
  have pair (p : Points) (hp : p ∈ M) := mem_powersetCard.mp (mem_filter.mp (h.1 hp)).1
  exact visit ⟨fun _ hp => (pair _ hp).1,fun _ hp => (pair _ hp).2,h.2.1⟩ h.1 (by omega)

theorem relabel (h : System V H) (ha : alpha V H ≤ 6) (lo : 6 ≤ V.card)
    (hi : V.card ≤ 11) (hc : H.card ≤ cap V.card) (hl : Local V H) (e : Equiv.Perm ℕ) :
    Built (V.image e) (rename e H) ∧ Local (V.image e) (rename e H) := by
  have sz := card_image_of_injective V e.injective
  exact ⟨generate (h.renameBy e.injective) (by rwa [alpha_rename e.injective])
    (by omega) (by omega) (by rw [sz,rename,card_image_of_injective _ (image_injective e.injective)]; exact hc),local_image hl e⟩

end SideLayers

open SideLayers

theorem SplitBounds.generate_both (s : SplitBounds V H a b c d X Y) (h : System V H)
    (e f : Equiv.Perm ℕ) :
    (Built (X.image e) (rename e (restrict H X)) ∧ Local (X.image e) (rename e (restrict H X))) ∧
    (Built (Y.image f) (rename f (restrict H Y)) ∧ Local (Y.image f) (rename f (restrict H Y))) := by
  have cx := s.cx
  have cy := s.cy
  have counts := s.counts
  dsimp only at counts
  constructor
  · apply relabel (h.restrictTo X) s.alphaX.le (by omega) (by omega) _ _ e
    · rw [cx,cap]; omega
    · refine ⟨?_,by omega⟩
      intro T ht sz
      rw [restrict_again H ht,if_neg (by omega)]
      exact s.leftCap T ht sz
  · apply relabel (h.restrictTo Y) s.alphaY.le (by omega) (by omega) _ _ f
    · rw [cy,cap]; omega
    · constructor
      · intro T ht sz
        rw [restrict_again H ht,if_pos cy]
        exact s.rightCap T ht sz
      · intro _ T ht sz
        rw [restrict_again H ht]
        exact s.six T ht sz

end A401266Lean
