import A403799Lean.Paths
import A403799Lean.TrianglePacking

/-! Connecting the optional polynomial cross-check to residual packings. -/
namespace A403799.Count
open Finset
variable {n : ℕ} {R : Type} [CommSemiring R]

def conflict (s t : Finset (Fin n)) : Prop := s ≠ t ∧ ¬ Compatible s t

instance : DecidableRel (@conflict n) :=
  fun _ _ => by unfold conflict Compatible; infer_instance

lemma conflict_sym : Symmetric (@conflict n) := by
  intro s t h
  exact ⟨h.1.symm,fun a => h.2 (by simpa [Compatible,inter_comm] using a)⟩

lemma conflict_irr : Irreflexive (@conflict n) := fun _ h => h.1 rfl

theorem packing_iff (S A : Finset (Finset (Fin n))) :
    A ∈ sets conflict S ↔ A ⊆ S ∧
      Set.Pairwise (↑A : Set (Finset (Fin n))) Compatible := by
  rw [mem_sets]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx y hy ne
    exact by_contra fun bad => h x hx y hy ⟨ne,bad⟩
  · intro h x hx y hy bad
    exact bad.2 (h hx hy bad.1)

/-- Group by number of residual triangles, including the empty choice. -/
theorem by_size (S : Finset (Finset (Fin n))) (z : R) :
    poly conflict z S = ∑ j ∈ range (S.card + 1),
      ((sets conflict S).filter (fun A => A.card = j)).card • z ^ j := by
  simp_rw [← sum_const, sum_filter]
  rw [sum_comm]
  unfold poly
  apply sum_congr rfl
  intro A h
  have mem : A.card ∈ range (S.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card ((packing_iff S A).mp h).1))
  simp [mem]

end A403799.Count
