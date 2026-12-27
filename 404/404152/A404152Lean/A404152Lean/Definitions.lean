import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! The extremal function for A404152. Both subsets must be nonempty.
They can overlap. The empty ambient set is included for convenience. -/

namespace A404152Lean
open Finset

def Good (B : Finset ℤ) : Prop :=
  ∀ ⦃S T : Finset ℤ⦄, S ⊆ B → T ⊆ B → S.Nonempty → T.Nonempty →
    S.sum id = T.sum id → S.card = T.card

def Has (A : Finset ℤ) (k : ℕ) : Prop :=
  ∃ B ⊆ A, B.card = k ∧ Good B

def Guaranteed (n k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n → Has A k

noncomputable def h (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Guaranteed n) n

variable {A B : Finset ℤ} {m n k : ℕ}

theorem Good.subset (g : Good A) (s : B ⊆ A) : Good B :=
  fun _ _ u v => g (u.trans s) (v.trans s)

theorem good_empty : Good ∅ := by
  intro S T s _ hs
  exact (hs.ne_empty (subset_empty.mp s)).elim

theorem Has.mono (ha : Has A k) (s : A ⊆ B) : Has B k := by
  obtain ⟨C, c, hc⟩ := ha
  exact ⟨C, c.trans s, hc⟩

theorem Has.shrink (ha : Has A k) (le : m ≤ k) : Has A m := by
  obtain ⟨C,c,rfl,g⟩ := ha
  obtain ⟨D,d,hd⟩ := exists_subset_card_eq le
  exact ⟨D,d.trans c,hd,g.subset d⟩

theorem guaranteed_zero (n : ℕ) : Guaranteed n 0 :=
  fun _ _ => ⟨∅, empty_subset _, rfl, good_empty⟩

theorem guaranteed_bound (g : Guaranteed n k) : k ≤ n := by
  let A := (range n).image (fun i : ℕ => (i : ℤ))
  have e : A.card = n := by
    unfold A
    rw [card_image_of_injective _ (Nat.cast_injective (R := ℤ)), card_range]
  obtain ⟨B,s,b,_⟩ := g A e
  simpa only [b, e] using card_le_card s

theorem h_spec (n : ℕ) : Guaranteed n (h n) := by
  classical
  unfold h
  exact Nat.findGreatest_spec (Nat.zero_le _) (guaranteed_zero n)

theorem le_h : k ≤ h n ↔ Guaranteed n k := by
  classical
  constructor
  · exact fun e C c => (h_spec n C c).shrink e
  · intro g
    exact Nat.le_findGreatest (guaranteed_bound g) g

theorem h_le (n : ℕ) : h n ≤ n := guaranteed_bound (h_spec n)

theorem witness_bound (e : A.card = n) (w : ¬ Has A k) : h n < k :=
  lt_of_not_ge fun hk => w (le_h.mp hk A e)

theorem h_mono (le : m ≤ n) : h m ≤ h n := by
  apply le_h.mpr
  intro C hc
  obtain ⟨D,d,hd⟩ := exists_subset_card_eq (le.trans hc.ge)
  exact (h_spec m D hd).mono d

theorem h_step (n : ℕ) : h (n+1) ≤ h n + 1 := by
  suffices h (n+1) - 1 ≤ h n by omega
  apply le_h.mpr
  intro C hc
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset C
  obtain ⟨D,d,hd,g⟩ := h_spec (n+1) (insert x C) (by simp [hx,hc])
  have s : D.erase x ⊆ C := by
    intro y hy
    exact (mem_insert.mp (d (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
  have b : h (n+1) - 1 ≤ (D.erase x).card := by
    by_cases u : x ∈ D
    · rw [card_erase_of_mem u, hd]
    · rw [erase_eq_of_notMem u, hd]; omega
  exact Has.shrink ⟨_,s,rfl,g.subset (erase_subset _ _)⟩ b

end A404152Lean
