import A401266Lean.TenNames

/-! After orienting the opposite edge, the model can be numbered in one of three modes. Only the first two modes sort the two choices at the first anchor. -/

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

theorem vertices : e 0 ∈ D ∧ e 1 ∈ D ∧ e 2 ∈ D := by
  simp only [n.added_iff]
  decide +kernel

include s h hv hc
theorem normalize (out : d ∈ X \ D) :
    ∃ f : ℕ → ℕ, Names H X D f ∧
      ((c = f 1) ∨ ((c ∉ D ∨ c = f 0) ∧
        ∃ l ∈ Y, ∃ r ∈ Y, l < r ∧
          ({a,l} : Points) ∈ row H (base a b Y) (f 1) ∧
          ({a,r} : Points) ∈ row H (base a b Y) (f 2))) := by
  by_cases q : c = e 1
  · exact ⟨e,n,.inl q⟩
  by_cases p : c = e 2
  · exact ⟨_,n.flip,.inl p⟩
  have m : c ∉ D ∨ c = e 0 := by
    rw [← n.chosen]
    simp [added,q,p]
    tauto
  obtain ⟨_,i,j⟩ := n.vertices
  have sub := (mem_restrict.mp n.block).2
  have ne (x : ℕ) (hx : x ∈ D) : x ≠ d := fun eq => (mem_sdiff.mp out).2 (eq ▸ hx)
  obtain ⟨l,hl,le⟩ := s.root_choice h hv hc (sub i) (ne _ i)
  obtain ⟨r,hr,re⟩ := s.root_choice h hv hc (sub j) (ne _ j)
  have diff := s.distinct_choices h (sub i) (show e 1 ≠ e 2 from fun eq => (by decide : (1:ℕ) ≠ 2) (n.inj eq)) le re
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact ⟨e,n,.inr ⟨m,l,hl,r,hr,lt,le,re⟩⟩
  · exact ⟨_,n.flip,.inr ⟨m,r,hr,l,hl,gt,re,le⟩⟩

end Names
end TenModel

end A401266Lean
