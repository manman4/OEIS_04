import A403114Lean.Certificates
import A403114Lean.Counting
import A403114Lean.UpperBounds
import A403114Lean.CycleFive

namespace A403114

/-- Check only the subsets of the forbidden size, rather than all colourings. -/
def noHomogeneousB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Bool :=
  @decide (∀ s ∈ (Finset.univ : Finset V).powersetCard r,
    homogeneousB G s = false) Finset.decidableDforallFinset

theorem homogeneous_card_lt_of_noHomogeneousB {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (h : noHomogeneousB G r = true)
    (s : Finset V) (hs : Homogeneous G (s : Set V)) : s.card < r := by
  classical
  have hn : ∀ t ∈ (Finset.univ : Finset V).powersetCard r,
      homogeneousB G t = false := by simpa [noHomogeneousB] using h
  by_contra hlt
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq (by omega : r ≤ s.card)
  have ht : t ∈ (Finset.univ : Finset V).powersetCard r := by
    simp [hcard]
  have hh : homogeneousB G t = true := (homogeneousB_iff G t).mpr
    (homogeneous_mono hs (by exact hts))
  have := hn t ht
  simp_all

/-- Quadratic residues modulo 17, expressed without any number-theory premise. -/
def residue17 (d : ℕ) : Prop :=
  d=1 ∨ d=2 ∨ d=4 ∨ d=8 ∨ d=9 ∨ d=13 ∨ d=15 ∨ d=16

instance (d : ℕ) : Decidable (residue17 d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def paley17 : SimpleGraph (Fin 17) where
  Adj v w := residue17 ((v.val+17-w.val)%17)
  symm := by
    have h : ∀ v w : Fin 17,
        residue17 ((v.val+17-w.val)%17) → residue17 ((w.val+17-v.val)%17) := by
      decide +kernel
    exact h
  loopless := by
    have h : ∀ v : Fin 17, ¬residue17 ((v.val+17-v.val)%17) := by
      decide +kernel
    exact h

instance : DecidableRel paley17.Adj := fun _ _ =>
  inferInstanceAs (Decidable (residue17 _))

/-- Kernel-checked exhaustion of the 2380 four-element subsets. -/
theorem paley17_no_four : noHomogeneousB paley17 4 = true := by
  decide +kernel

theorem paley17_homogeneous_card_le_three (s : Finset (Fin 17))
    (hs : Homogeneous paley17 (s : Set (Fin 17))) : s.card ≤ 3 := by
  have := homogeneous_card_lt_of_noHomogeneousB paley17 paley17_no_four s hs
  omega

end A403114
