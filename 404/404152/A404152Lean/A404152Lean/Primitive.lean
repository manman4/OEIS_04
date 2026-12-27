import A404152Lean.Visit
import Mathlib.Data.Rat.Lemmas

/-! Arithmetic of a terminal primitive ray. The coordinate forms recover
the original entries, which need not themselves be differences. -/
namespace A404152Lean.Cone

variable {ι κ : Type}

def CoprimeEntries (u : κ → ℤ) : Prop :=
  ∀ d : ℤ, 0 < d → (∀ i, d ∣ u i) → d = 1

theorem den_dvd_entry (q : ℚ) {u v : ℤ} (e : (v : ℚ) = q * u) :
    (q.den : ℤ) ∣ u := by
  have dn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q.num : ℚ) * u = (q.den : ℚ) * v := by
    have hv := (div_eq_iff dn).mp (Rat.num_div_den q)
    rw [e,← mul_assoc,mul_comm (q.den : ℚ) q,← hv]
  have hz : q.num * u = (q.den : ℤ) * v := by exact_mod_cast he
  have h : (q.den : ℤ) ∣ q.num * u := ⟨v,hz⟩
  have a := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_natCast] at a
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact q.reduced.symm.dvd_of_dvd_mul_left a

theorem integral_factor (q : ℚ) {u v : κ → ℤ} (p : CoprimeEntries u)
    (e : ∀ i, (v i : ℚ) = q * u i) : (q.num : ℚ) = q := by
  have d : (q.den : ℤ) = 1 := p q.den (by exact_mod_cast q.den_pos)
    (fun i => den_dvd_entry q (e i))
  have d' : q.den = 1 := by exact_mod_cast d
  simpa only [d',Nat.cast_one,div_one] using Rat.num_div_den q

def Reads (f : κ → Row ι) (x : Point ι) (u : κ → ℤ) : Prop :=
  ∀ i, f i x = (u i : ℚ)

theorem terminal_factor {f : κ → Row ι} {x r : Point ι} {u v : κ → ℤ}
    (p : CoprimeEntries u) (a : Reads f r u) (b : Reads f x v)
    (h : Hull {r} x) (nz : x ≠ 0) :
    ∃ m : ℤ, 0 < m ∧ ∀ i, v i = m * u i := by
  obtain ⟨q,t,rfl⟩ := one_ray.mp h
  have pos : 0 < q := lt_of_le_of_ne t (fun e => nz (by rw [← e,zero_smul]))
  have e : ∀ i, (v i : ℚ) = q * u i := fun i => by
    rw [← b i,map_smul,a i,smul_eq_mul]
  have j := integral_factor q p e
  refine ⟨q.num,?_,?_⟩
  · have k : (0:ℚ) < q.num := by rwa [j]
    exact_mod_cast k
  · intro i
    have k : (v i : ℚ) = (q.num : ℚ) * u i := by rw [j,e]
    exact_mod_cast k

def Pattern (odd : κ → Prop) (u : κ → ℤ) : Prop :=
  ∀ i, odd i ↔ u i % 2 = 1

theorem factor_pattern {odd : κ → Prop} {u v : κ → ℤ} {m : ℤ}
    (h : Pattern odd v) (o : ∃ i, odd i) (e : ∀ i, v i = m * u i) :
    m % 2 = 1 ∧ Pattern odd u := by
  obtain ⟨i,hi⟩ := o
  have a := (h i).mp hi
  rw [e i,Int.mul_emod] at a
  have mo : m % 2 = 1 := by
    by_contra ne
    have z : m % 2 = 0 := by omega
    simp [z] at a
  refine ⟨mo,fun j => ?_⟩
  rw [h j,e j,Int.mul_emod,mo,one_mul,Int.emod_emod]

/-- The parity rule restricts only cones represented by a single primitive
ray. With no prescribed odd entry the caller uses unrestricted. -/
def parityRule [Fintype ι] (f : κ → Row ι) (odd : κ → Prop) (o : ∃ i, odd i) :
    FilterRule ι where
  allowed x := ∃ v, Reads f x v ∧ Pattern odd v
  keep R := ∀ r, R = {r} → ∀ u, Reads f r u → CoprimeEntries u → Pattern odd u
  safe := by
    rintro R x _ ⟨v,hv,pat⟩ _ h r rfl u a p
    have nz : x ≠ 0 := by
      intro z
      obtain ⟨i,j⟩ := o
      have e := hv i
      have ne : v i ≠ 0 := by have := (pat i).mp j; omega
      rw [z,map_zero] at e
      apply ne
      exact_mod_cast e.symm
    obtain ⟨m,_,e⟩ := terminal_factor p a hv h nz
    exact (factor_pattern pat o e).2

end A404152Lean.Cone
