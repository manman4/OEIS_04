import A404152Lean.Coordinates

/-! The gcd is taken on the integer entries, not on a list of
coefficients of the equations. Division rescales every gap equally. -/
namespace A404152Lean.Cone
open Finset
variable {ι κ : Type}

def common (v : κ → ℤ) (is : List κ) : ℕ :=
  is.foldl (fun g i => Nat.gcd g (v i).natAbs) 0

theorem common_spec (v : κ → ℤ) (is : List κ) (d : ℤ) :
    d ∣ (common v is : ℤ) ↔ ∀ i ∈ is, d ∣ v i := by
  suffices ∀ g : ℕ, d.natAbs ∣ is.foldl (fun a i => Nat.gcd a (v i).natAbs) g ↔
      d.natAbs ∣ g ∧ ∀ i ∈ is, d ∣ v i by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,common,this]
    simp
  induction is with
  | nil => simp
  | cons i is ih =>
    intro g
    rw [List.foldl_cons,ih,Nat.dvd_gcd_iff,Int.natAbs_dvd_natAbs]
    simp [and_assoc]

variable [Fintype κ]

noncomputable def divisor (v : κ → ℤ) : ℤ := common v univ.toList

theorem divisor_spec (v : κ → ℤ) (d : ℤ) :
    d ∣ divisor v ↔ ∀ i, d ∣ v i := by
  simp only [divisor,common_spec,mem_toList,mem_univ,true_implies]

theorem divisor_pos {v : κ → ℤ} (nz : ∃ i, v i ≠ 0) : 0 < divisor v := by
  have h : 0 ≤ divisor v := Int.natCast_nonneg _
  obtain ⟨i,hi⟩ := nz
  have q := (divisor_spec v _).mp (dvd_refl _) i
  exact lt_of_le_of_ne h (by intro e; rw [← e,zero_dvd_iff] at q; exact hi q)

noncomputable def primitivePart (v : κ → ℤ) : κ → ℤ :=
  fun i => v i / divisor v

theorem divisor_mul (v : κ → ℤ) (i : κ) : divisor v * primitivePart v i = v i :=
  Int.mul_ediv_cancel' ((divisor_spec v _).mp (dvd_refl _) i)

theorem primitivePart_coprime {v : κ → ℤ} (nz : ∃ i, v i ≠ 0) :
    CoprimeEntries (primitivePart v) := by
  have pos := divisor_pos nz
  intro d hd h
  have q : divisor v * d ∣ divisor v := by
    apply (divisor_spec _ _).mpr
    intro i
    rw [← divisor_mul v i]
    exact mul_dvd_mul_left _ (h i)
  have u := Int.le_of_dvd pos q
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using u :
    divisor v * d ≤ divisor v * 1) pos) (by omega)

theorem divide_reads {f : κ → Row ι} {x : Point ι} {v : κ → ℤ}
    (r : Reads f x v) (nz : ∃ i, v i ≠ 0) :
    Reads f ((divisor v : ℚ)⁻¹ • x) (primitivePart v) := by
  have pos : (0:ℚ) < divisor v := by exact_mod_cast divisor_pos nz
  intro i
  rw [map_smul,r i,smul_eq_mul,← divisor_mul v i,Int.cast_mul,inv_mul_cancel_left₀ pos.ne']

theorem divide_hull (x z : Point ι) {v : κ → ℤ} (nz : ∃ i, v i ≠ 0) :
    Hull {((divisor v : ℚ)⁻¹ • x)} z ↔ Hull {x} z := by
  have pos : (0:ℚ) < divisor v := by exact_mod_cast divisor_pos nz
  apply rescaled_hull
  constructor
  · rintro _ (rfl : _ = (divisor v : ℚ)⁻¹ • x)
    exact ⟨x,rfl,_,inv_pos.mpr pos,rfl⟩
  · intro u h
    have e : u = x := h
    subst u
    exact ⟨_,rfl,_,pos,(smul_inv_smul₀ pos.ne' x).symm⟩

omit [Fintype κ] in
theorem cross_entries {f : κ → Row ι} {x y : Point ι} {u v : κ → ℤ}
    (a : Reads f x u) (b : Reads f y v) {L : Row ι} {d e : ℤ}
    (p : L x = d) (q : L y = e) :
    Reads f (cross L x y) (fun i => d*v i - e*u i) := by
  intro i
  simp only [cross,map_sub,map_smul,smul_eq_mul,p,q,a i,b i,Int.cast_sub,Int.cast_mul]

theorem cross_primitive {f : κ → Row ι} {x y : Point ι} {u v : κ → ℤ}
    (a : Reads f x u) (b : Reads f y v) {L : Row ι} {d e : ℤ}
    (p : L x = d) (q : L y = e) (pd : 0 < d) (ne : e < 0)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (nz : ∃ i, u i ≠ 0) :
    let w := fun i => d*v i - e*u i
    0 < divisor w ∧ CoprimeEntries (primitivePart w) ∧
      (∀ i, 0 ≤ primitivePart w i) ∧
      Reads f ((divisor w : ℚ)⁻¹ • cross L x y) (primitivePart w) ∧
      ∀ z, Hull {((divisor w : ℚ)⁻¹ • cross L x y)} z ↔ Hull {cross L x y} z := by
  let w := fun i => d*v i - e*u i
  have pos : ∃ i, w i ≠ 0 := by
    obtain ⟨i,hi⟩ := nz
    have t := mul_neg_of_neg_of_pos ne (lt_of_le_of_ne (hu i) (Ne.symm hi))
    exact ⟨i,(sub_pos.mpr (t.trans_le (mul_nonneg pd.le (hv i)))).ne'⟩
  refine ⟨divisor_pos pos,primitivePart_coprime pos,?_,divide_reads (cross_entries a b p q) pos,
    fun z => divide_hull _ z pos⟩
  intro i
  exact Int.ediv_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ne.le (hu i)).trans
    (mul_nonneg pd.le (hv i)))) (divisor_pos pos).le

end A404152Lean.Cone
