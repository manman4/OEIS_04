import A401266Lean.Definitions

namespace A401266Lean.Graph

private theorem quarter_aux (a b : ℕ) (h : a ≤ b) :
    4 * (a*b) ≤ (a+b)*(a+b) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm c a]
  omega

theorem quarter (a b : ℕ) : 4 * (a*b) ≤ (a+b)*(a+b) := by
  rcases le_total a b with h|h
  · exact quarter_aux a b h
  · rw [Nat.mul_comm a b,Nat.add_comm a b]
    exact quarter_aux b a h

theorem odd_eq {a b r : ℕ} (hs : a + b = 2*r+1) (h : r*(r+1) ≤ a*b) :
    (a = r ∧ b = r+1) ∨ (a = r+1 ∧ b = r) := by
  have small : ∀ x y : ℕ, x+y = 2*r+1 → x ≤ y → r*(r+1) ≤ x*y → x = r := by
    intro x y he hxy hprod
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show x ≤ r by omega)
    have hy : y = x + d + d + 1 := by omega
    rw [hy,hd] at hprod
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d x,Nat.mul_one] at hprod
    omega
  rcases le_total a b with hle|hle
  · have := small a b hs hle h
    omega
  · have := small b a (by omega) hle (by rwa [Nat.mul_comm b a])
    omega

theorem peel_arithmetic {n q e f : ℕ} (hq : q = n+3)
    (he : e ≤ f+q) (hf : 4*f ≤ n*n) :
    4*e + 2*q ≤ q*q + 9 := by
  subst q
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem odd_square (r : ℕ) : (2*r+1)*(2*r+1) = 4*(r*(r+1))+1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_left_comm r 2]
  omega

end A401266Lean.Graph
