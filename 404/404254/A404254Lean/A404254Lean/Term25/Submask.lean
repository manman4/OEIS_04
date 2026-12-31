import A404254Lean.Term25.Enumeration

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

/-- The loop visits the largest strictly smaller submask at every step. -/
theorem predecessor_bound {b m x : ℕ} (hb : b &&& m = b)
    (hx : x &&& m = x) (lt : x < b) : x ≤ (b-1) &&& m := by
  induction b using Nat.strong_induction_on generalizing x m with
  | h b ih =>
    have h : b / 2 &&& m / 2 = b / 2 := by rw [← Nat.and_div_two,hb]
    by_cases odd : b % 2 = 1
    · have e : ((b-1) &&& m) / 2 = b / 2 := by
        rw [Nat.and_div_two,show (b-1)/2 = b/2 by omega,h]
      omega
    have y : x / 2 &&& m / 2 = x / 2 := by rw [← Nat.and_div_two,hx]
    have d := ih (b/2) (by omega) h y (by omega)
    have e : ((b-1) &&& m) / 2 = (b/2-1) &&& m/2 := by
      rw [Nat.and_div_two,show (b-1)/2 = b/2-1 by omega]
    have p : ((b-1) &&& m) % 2 = x % 2 ∨ x % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one x with t|t
      · exact .inr t
      have u := Nat.testBit_and x m 0
      rw [hx] at u
      simp only [Nat.testBit_zero,t,decide_true,Bool.true_and] at u
      have v := Nat.testBit_and (b-1) m 0
      simp only [Nat.testBit_zero,show (b-1)%2 = 1 by omega,decide_true,Bool.true_and,← u] at v
      exact .inl (by rw [t]; exact of_decide_eq_true v)
    omega

def down (m b : ℕ) : List ℕ :=
  if h : b = 0 then [0] else
    b :: down m ((b-1) &&& m)
termination_by b
decreasing_by exact lt_of_le_of_lt Nat.and_le_left (by omega)

theorem down_spec (m b : ℕ) (h : b &&& m = b) :
    (down m b).Nodup ∧ ∀ x, x ∈ down m b ↔ x ≤ b ∧ x &&& m = x := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [down]
    split
    next e => subst b; simp
    next e =>
      have l : (b-1) &&& m < b := lt_of_le_of_lt Nat.and_le_left (by omega)
      obtain ⟨d,u⟩ := ih _ l (by rw [Nat.and_assoc,Nat.and_self])
      refine ⟨List.nodup_cons.mpr ⟨fun p => (not_le.mpr l) ((u b).mp p).1,d⟩,?_⟩
      intro x
      rw [List.mem_cons,u]
      constructor
      · rintro (rfl|⟨a,c⟩)
        · exact ⟨le_rfl,h⟩
        exact ⟨a.trans l.le,c⟩
      rintro ⟨a,c⟩
      exact a.eq_or_lt.imp_right fun t => ⟨predecessor_bound h c t,c⟩

theorem all_submasks (m x : ℕ) : x ∈ down m m ↔ x &&& m = x := by
  rw [(down_spec m m (Nat.and_self m)).2]
  exact ⟨And.right,fun h => ⟨h ▸ (Nat.and_le_right (n:=x) (m:=m)),h⟩⟩

end A404254Lean.Term25
