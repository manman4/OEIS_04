import A404254Lean.LowerFourteen

namespace A404254Lean
open Finset Graph

theorem F_step (n : ℕ) : F n ≤ F (n+1) ∧ F (n+1) ≤ F n + 1 := by
  obtain ⟨G,s,hs,f,e⟩ := F_attained n
  have hz : s.sup id + 1 ∉ s := by
    intro h
    have k : s.sup id + 1 ≤ s.sup id := le_sup (f:=id) h
    omega
  refine ⟨F_mono (by omega),F_upper (G:=isolate G (s.sup id+1)) (s:=insert (s.sup id+1) s)
    (by rw [card_insert_of_notMem hz,hs]) (free_isolate f) ?_⟩
  rw [b_isolate G hz,e]

theorem fourteenth : F 14 = 6 :=
  le_antisymm ((F_step 13).2.trans (Nat.add_le_add_right upper_thirteen 1)) lower_fourteen

theorem first_fourteen :
    ((List.range 14).map fun i => F (i+1)) = [1,2,2,2,3,4,4,4,4,5,5,5,5,6] := by
  change ((List.range 13).map fun i => F (i+1)) ++ [F 14] = _
  rw [first_thirteen,fourteenth]
  rfl

end A404254Lean
