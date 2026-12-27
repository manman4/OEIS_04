import A404152Lean.Signs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Normalized child cones and the strict dimension decrease. -/
namespace A404152Lean.Cone
variable {ι : Type} {R S : Rays ι} {L : Row ι} {x : Point ι}

theorem hull_span (h : Hull R x) : x ∈ Submodule.span ℚ R := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | ray i => exact Submodule.subset_span i
  | add _ _ a b => exact Submodule.add_mem _ a b
  | mul _ _ a => exact Submodule.smul_mem _ _ a

theorem cut_span_lt (m : Mixed R L) (e : ∀ z, Hull S z ↔ Hull R z ∧ L z = 0) :
    Submodule.span ℚ S < Submodule.span ℚ R := by
  have sub : Submodule.span ℚ S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro z i
    exact LinearMap.mem_ker.mpr ((e z).mp (.ray i)).2
  refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
  · intro z i
    exact hull_span ((e z).mp (.ray i)).1
  · intro le
    obtain ⟨u,i,p⟩ := m.1
    exact p.ne' (LinearMap.mem_ker.mp (sub (le (Submodule.subset_span i))))

theorem cut_finite (f : R.Finite) (L : Row ι) : (cut R L).Finite := by
  apply (f.union ((f.prod f).image (fun p => cross L p.1 p.2))).subset
  rintro z (⟨i,_⟩ | ⟨u,i,w,j,_,_,rfl⟩)
  · exact Or.inl i
  · exact Or.inr ⟨(u,w),⟨i,j⟩,rfl⟩

/-- A normalizer may choose any positive scaling for each ray. -/
structure Normalizer (ι : Type) where
  run : Point ι → Point ι
  spec : ∀ u, ∃ c : ℚ, 0 < c ∧ run u = c • u

theorem Normalizer.rescaled (N : Normalizer ι) (R : Rays ι) :
    Rescaled R (N.run '' R) := by
  constructor
  · intro u i
    obtain ⟨c,p,e⟩ := N.spec u
    exact ⟨N.run u,⟨u,i,rfl⟩,c⁻¹,inv_pos.mpr p,by rw [e,inv_smul_smul₀ p.ne']⟩
  · rintro _ ⟨u,i,rfl⟩
    exact ⟨u,i,N.spec u⟩

variable [Fintype ι] {N : Normalizer ι}
def child (N : Normalizer ι) (R : Rays ι) (L : Row ι) : Rays ι :=
  N.run '' minimal (cut R L)

structure Valid (R : Rays ι) : Prop where
  reg : Regular R
  live : Live R
  finite : R.Finite

theorem child_exact (v : Valid R) (N : Normalizer ι) (L : Row ι) (z : Point ι) :
    Hull (child N R L) z ↔ Hull R z ∧ L z = 0 :=
  retained_exact v.reg v.live L (N.rescaled _) z

theorem child_valid (v : Valid R) (N : Normalizer ι) (L : Row ι) :
    Valid (child N R L) := by
  constructor
  · apply regular_transfer (cut_regular v.reg L)
    intro z
    rw [child_exact v, cut_exact]
  · rintro _ ⟨u,i,rfl⟩
    obtain ⟨j,p⟩ := cut_live v.reg v.live L u i.1
    obtain ⟨c,q,e⟩ := N.spec u
    rw [e]
    exact ⟨j,mem_supp.mpr (mul_pos q (mem_supp.mp p))⟩
  · exact ((cut_finite v.finite L).subset (show minimal (cut R L) ⊆ cut R L from
      fun _ i => i.1)).image _

noncomputable def dim (R : Rays ι) : ℕ := Module.finrank ℚ (Submodule.span ℚ R)

theorem child_smaller (v : Valid R) (N : Normalizer ι) (m : Mixed R L) :
    dim (child N R L) < dim R :=
  Submodule.finrank_lt_finrank_of_lt (cut_span_lt m (child_exact v N L))

theorem child_survives (v : Valid R) (N : Normalizer ι)
    (h : Hull R x) (e : L x = 0) (p : Interior x) :
    Covered (child N R L) ∧ Hull (child N R L) x := by
  have a := (child_exact v N L x).mpr ⟨h,e⟩
  exact ⟨(covered_iff (child_valid v N L).reg).mpr ⟨x,a,p⟩,a⟩

end A404152Lean.Cone
