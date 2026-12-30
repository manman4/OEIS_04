import A404254Lean.LargeB
import A404254Lean.Profile

/-! Combining endpoints. The hypothesis at 18 is kept explicit.
The direct reduction at 21 has a separate interface. -/
namespace A404254Lean

theorem bounds_18_21 {n : ℕ} (l : 18 ≤ n) (r : n ≤ 21) :
    6 ≤ F n ∧ F n ≤ 7 :=
  ⟨lower_fourteen.trans (F_mono (by omega)),(F_mono r).trans upper_twenty_one⟩

theorem direct_endpoint (step : ∀ (G : Graph) (s : Vertices), s.card = 21 →
    G.free s 5 → G.hits s 7 →
    (∀ v ∈ s, (G.nbr s v).card ≤ 11) ∧ G.commonMissLE s 2) : F 21 = 7 :=
  le_antisymm upper_twenty_one (direct_reduction step)

theorem first_twenty_one_of_lower (lower : 7 ≤ F 18) :
    ((List.range 21).map fun i => F (i+1)) =
      [1,2,2,2,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7] := by
  change ((List.range 17).map fun i => F (i+1)) ++ [F 18,F 19,F 20,F 21] = _
  rw [first_seventeen,last_interval lower upper_twenty_one (n:=18) (by decide) (by decide),
    last_interval lower upper_twenty_one (n:=19) (by decide) (by decide),
    last_interval lower upper_twenty_one (n:=20) (by decide) (by decide),
    last_interval lower upper_twenty_one (n:=21) (by decide) (by decide)]
  rfl

end A404254Lean
