import A403799Lean.PackingCounts
import Mathlib.Algebra.Polynomial.Coeff

/-! Justification for truncating the independence polynomial at every
node of the optional packing-count calculation. Arrays are zero-extended. -/
namespace A403799.Count
open Finset Polynomial

abbrev CoeffTable := ℕ → ℕ

def crop (K : ℕ) (a : CoeffTable) : CoeffTable := fun i => if i ≤ K then a i else 0

def convolution (a b : CoeffTable) : CoeffTable :=
  fun k => ∑ ij ∈ antidiagonal k, a ij.1 * b ij.2

/-- Constants and X can be loaded directly. Each arithmetic operation
may discard every entry of degree greater than K. This covers products
of components and the shifted sums for deletion, paths and cycles. -/
inductive Evaluates (K : ℕ) : ℕ[X] → CoeffTable → Prop
  | input (p : ℕ[X]) : Evaluates K p (crop K p.coeff)
  | add {p q a b} (l : Evaluates K p a) (r : Evaluates K q b) :
      Evaluates K (p + q) (crop K (fun i => a i + b i))
  | mul {p q a b} (l : Evaluates K p a) (r : Evaluates K q b) :
      Evaluates K (p * q) (crop K (convolution a b))

theorem low_coeff {K p a} (e : Evaluates K p a) (k : ℕ) (hk : k ≤ K) :
    a k = p.coeff k := by
  induction e generalizing k with
  | input => exact if_pos hk
  | add _ _ l r => simp only [crop,if_pos hk,coeff_add,l k hk,r k hk]
  | mul _ _ l r =>
    simp only [crop,if_pos hk,convolution,coeff_mul]
    apply sum_congr rfl
    intro z hz
    have eq : z.1 + z.2 = k := mem_antidiagonal.mp hz
    rw [l z.1 (by omega),r z.2 (by omega)]

theorem truncated_packings {n K : ℕ} (S : Finset (Finset (Fin n))) {a}
    (e : Evaluates K (poly conflict (X : ℕ[X]) S) a) {k} (hk : k ≤ K) :
    a k = ((sets conflict S).filter fun A => A.card = k).card := by
  rw [low_coeff e k hk,poly,finset_sum_coeff]
  simp only [coeff_X_pow,eq_comm (a := k),← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

end A403799.Count
