import A403799Lean.EqualityCase

/-! Checking each four-set suffices, irrespective of how the table was found. -/
namespace A403799
open Finset
variable {n k : ℕ}

def passes (c : Coloring n k) : Bool :=
  decide (∀ s ∈ (univ : Finset (Fin n)).powersetCard 4, 5 ≤ ((edges s).image c).card)

theorem passes_iff (c : Coloring n k) : passes c = true ↔ Valid c := by
  simp [passes,Valid,mem_powersetCard]

theorem upper (c : Coloring n k) (ok : passes c = true) : a n ≤ k :=
  le_iff.mpr ⟨c,(passes_iff c).mp ok⟩

def target (n : ℕ) := if n ≤ 6 then 5 else if n ≤ 8 then 7 else n-1

theorem small_lower (lo : 4 ≤ n) (hi : n ≤ 13) : ¬ Feasible n (target n - 1) := by
  unfold target
  split_ifs with h g
  · exact fun x => (by decide : ¬ 5 ≤ 4) (four_bound lo x)
  · have : n = 7 ∨ n = 8 := by omega
    rcases this with rfl|rfl
    · exact small_exclusions.2.1
    · exact small_exclusions.2.2
  · by_cases he : n = 13
    · subst n; exact thirteen
    · rw [Nat.sub_sub]; exact nine_to_twelve (by omega) (by omega)

theorem small_exact (lo : 4 ≤ n) (hi : n ≤ 13)
    (c : Coloring n (target n)) (ok : passes c = true) : a n = target n := by
  have h := upper c ok
  have h' : ¬ a n ≤ target n - 1 := mt le_iff.mp (small_lower lo hi)
  omega

/-- Doubling and tripling cancel modulo 11 or 13, the two algebraic
obstructions for the finite and infinite point constructions. -/
theorem cyclic_cancel {p x y : ℕ} (hp : p = 11 ∨ p = 13) (hx : x < p) (hy : y < p)
    (h : (2*x)%p = (2*y)%p ∨ (3*x)%p = (3*y)%p) : x = y := by
  rcases hp with rfl|rfl <;> omega


/-- Two different opposite pairs cannot both repeat. In the second
case the fourth point is infinity. Vertex order is immaterial: use x
as the common finite vertex in the two equalities. -/
theorem midpoint_obstruction {p x y z w : ℕ} (hp : p = 11 ∨ p = 13)
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (h : ((x+y)%p = (z+w)%p ∧ (x+z)%p = (y+w)%p) ∨
         ((x+y)%p = (2*z)%p ∧ (x+z)%p = (2*y)%p)) :
    y = z := by
  rcases hp with rfl|rfl <;> rcases h with ⟨a,b⟩|⟨a,b⟩ <;> omega

/-- Incident finite edges or a finite edge and the infinity edge at
the same residue never collide. Colours are written doubled. -/
theorem midpoint_incident {p x y z : ℕ} (hp : p = 11 ∨ p = 13)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (h : (x+y)%p = (x+z)%p ∨ (2*y)%p = (2*z)%p) :
    y = z := by
  rcases hp with rfl|rfl <;> omega

end A403799
