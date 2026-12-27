import A404152Lean.Terminal
import Mathlib.Data.Finset.Sort

/-! Increasing positive integers and their adjacent differences.
Coordinates start at zero. The first gap is measured from zero. -/
namespace A404152Lean.Cone
open Finset
variable {n : ℕ}

def slot (n t : ℕ) : Row (Fin n) :=
  if h : t < n then LinearMap.proj (φ := fun _ : Fin n => ℚ) ⟨t,h⟩ else 0

def cumulative (i : Fin n) : Row (Fin n) :=
  ∑ t ∈ range (i.val + 1), slot n t

theorem cumulative_unit (i j : Fin n) :
    cumulative i (unit j) = if j ≤ i then 1 else 0 := by
  have s : ∀ t ∈ range (i.val + 1), slot n t (unit j) = if t = j.val then 1 else 0 := by
    intro t ht
    have h : t < n := lt_of_lt_of_le (mem_range.mp ht) i.isLt
    simp [slot,h,unit,Fin.ext_iff]
  rw [cumulative,LinearMap.sum_apply,sum_congr rfl s]
  simp

def valueAt (v : Fin n → ℤ) : ℕ → ℚ
  | 0 => 0
  | i+1 => if h : i < n then v ⟨i,h⟩ else 0

def gaps (v : Fin n → ℤ) : Point (Fin n) :=
  fun i => valueAt v (i.val+1) - valueAt v i.val

theorem cumulative_reads (v : Fin n → ℤ) : Reads cumulative (gaps v) v := by
  intro i
  have step : ∀ t ∈ range (i.val+1),
      slot n t (gaps v) = valueAt v (t+1) - valueAt v t := by
    intro t ht
    have h : t < n := lt_of_lt_of_le (mem_range.mp ht) i.isLt
    simp [slot,h,gaps]
  rw [cumulative,LinearMap.sum_apply,sum_congr rfl step, sum_range_sub]
  simp [valueAt]

theorem gaps_interior {v : Fin n → ℤ} (p : ∀ i, 0 < v i) (s : StrictMono v) :
    Interior (gaps v) := by
  rintro ⟨i,h⟩
  apply sub_pos.mpr
  cases i with
  | zero => simpa [valueAt,h] using p ⟨0,h⟩
  | succ i =>
    have t := Nat.lt_of_succ_lt h
    have q := s (show (⟨i,t⟩ : Fin n) < ⟨i+1,h⟩ from Nat.lt_succ_self i)
    simpa [valueAt,h,t] using q

theorem ordered_entries {A : Finset ℤ} (e : A.card = n) (p : Positive A) :
    ∃ v : Fin n → ℤ, Function.Injective v ∧ entries v = A ∧ Interior (gaps v) := by
  refine ⟨A.orderEmbOfFin e,(A.orderEmbOfFin e).injective,A.image_orderEmbOfFin_univ e,
    gaps_interior ?_ (A.orderEmbOfFin e).strictMono⟩
  exact fun i => p _ (A.orderEmbOfFin_mem e i)

end A404152Lean.Cone
