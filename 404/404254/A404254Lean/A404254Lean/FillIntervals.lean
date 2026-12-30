import A404254Lean.Verifier

/-! The interval loop has a filled prefix. An unassigned position carries
no value until the corresponding iteration writes it. -/
namespace A404254Lean
open Finset Graph

def filled (out : ℕ → Option ℕ) (next : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 21 → out i = if i < next then some (F i) else none

def fill (out : ℕ → Option ℕ) (l r k : ℕ) (i : ℕ) : Option ℕ :=
  if l ≤ i ∧ i ≤ r then some k else out i

theorem filled_base : filled (fun _ => none) 1 := by
  intro i h _
  simp [Nat.not_lt.mpr h]

theorem fill_step {out : ℕ → Option ℕ} {next l r k : ℕ} {G : Graph}
    (a : filled out next) (start : l = next) (bounds : 1 ≤ l ∧ l ≤ r ∧ r ≤ 21)
    (low : k ≤ F l) (f : ¬someSubset r 5 G.allPairs)
    (stop : (∀ j ≤ k, someSubset r j (fun w => ¬G.anyTriple w)) ∧
        (k = r ∨ ¬someSubset r (k+1) (fun w => ¬G.anyTriple w))) :
    filled (fill out l r k) (r+1) ∧
      ∀ i, l ≤ i → i ≤ r → out i = none ∧ fill out l r k i = some (F i) := by
  have upper := F_upper (card_range r) (verify_five.mp f) (verify_stop.mp stop).symm.le
  subst next
  have e : ∀ i, l ≤ i → i ≤ r → out i = none ∧ fill out l r k i = some (F i) := by
    intro i h u
    rw [a i (bounds.1.trans h) (u.trans bounds.2.2),squeeze low upper h u]
    simp [fill,h,u,Nat.not_lt.mpr h]
  refine ⟨?_,e⟩
  intro i p q
  by_cases b : l ≤ i ∧ i ≤ r
  · rw [(e i b.1 b.2).2,if_pos (by omega)]
  · rw [fill,if_neg b,a i p q]
    have u : i < l ↔ i < r + 1 := by omega
    simp only [u]

theorem filled_end {out : ℕ → Option ℕ} (a : filled out 22) :
    ∀ i, 1 ≤ i → i ≤ 21 → out i = some (F i) := by
  intro i h b
  rw [a i h b,if_pos (by omega)]

end A404254Lean
