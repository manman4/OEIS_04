import A404152Lean.Scaling

/-! Normalize a potential counterexample by removing zero and a common factor.
Primitivity is expressed by its positive common divisors. -/
namespace A404152Lean
open Finset

def Primitive (A : Finset ℤ) : Prop :=
  ∀ d : ℤ, 0 < d → (∀ x ∈ A, d ∣ x) → d = 1

variable {A : Finset ℤ} {k : ℕ}

theorem Primitive.has_odd (p : Primitive A) : ∃ x ∈ A, x % 2 = 1 := by
  by_contra h
  have e := p 2 (by decide) (by
    intro y i
    have ne : y % 2 ≠ 1 := fun j => h ⟨y,i,j⟩
    omega)
  omega

theorem Primitive.reflect (p : Primitive A) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    Primitive (scale d A) := by
  intro m hm u
  apply p m hm
  intro x hx
  have i : d*x ∈ scale d A := mem_image_of_mem _ hx
  rcases hd with rfl | rfl <;> simpa using u _ i

theorem primitive_representative (z : (0:ℤ) ∉ A) (ne : A.Nonempty) :
    ∃ B : Finset ℤ, Primitive B ∧ ∃ d : ℤ, 0 < d ∧ scale d B = A := by
  obtain ⟨x,hx⟩ := ne
  have nz : x ≠ 0 := fun eq => z (eq ▸ hx)
  let F := (range (x.natAbs + 1)).filter (fun i : ℕ => 0 < i ∧ ∀ a ∈ A, (i : ℤ) ∣ a)
  have one : 1 ∈ F := by
    have t := Int.natAbs_pos.mpr nz
    simp [F]; omega
  let m := F.max' ⟨1,one⟩
  have mm : m ∈ F := max'_mem _ _
  obtain ⟨hm,div⟩ := (mem_filter.mp mm).2
  have hm' : (0:ℤ) < m := by omega
  let B := A.image (fun a => a / (m:ℤ))
  have eq : scale m B = A := by
    unfold scale B
    rw [image_image]
    exact (image_congr (g := id) (fun a ha => Int.mul_ediv_cancel' (div a ha))).trans image_id
  refine ⟨B,?_,(m:ℤ),hm',eq⟩
  intro d hd v
  have all : ∀ a ∈ A, ((m:ℤ)*d) ∣ a := by
    intro a ha
    have hb : a / (m:ℤ) ∈ B := mem_image_of_mem _ ha
    obtain ⟨b,hb'⟩ := v _ hb
    exact ⟨b,by rw [mul_assoc,← hb',Int.mul_ediv_cancel' (div a ha)]⟩
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr (all x hx))
  have fst : (m:ℤ)*d > 0 := Int.mul_pos hm' hd
  let i := ((m:ℤ)*d).natAbs
  have co : (i:ℤ) = (m:ℤ)*d := by unfold i; omega
  have im : i ∈ F := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),
    by omega,by rw [co]; exact all⟩
  have le : i ≤ m := le_max' _ _ im
  have a : (m:ℤ)*d ≤ (m:ℤ)*1 := by omega
  have c := Int.le_of_mul_le_mul_left a hm'
  omega

structure Normalized (A : Finset ℤ) : Prop where
  size : A.card = 29
  nz : (0:ℤ) ∉ A
  prim : Primitive A
  many : 15 ≤ (A.filter (0 < ·)).card
  bad : ¬ Has A 6

theorem normalize30 (a : A.card = 30) (bad : ¬ Has A 6) :
    ∃ C, Normalized C := by
  obtain ⟨B,s,b,z⟩ := nonzero_part (m := 29) a
  obtain ⟨D,p,d,hd,eq⟩ := primitive_representative z (card_pos.mp (by omega))
  have c : D.card = 29 := by rw [← scale_card hd.ne' D,eq,b]
  have u : (0:ℤ) ∉ D := by
    intro i
    have j : d*0 ∈ scale d D := mem_image_of_mem _ i
    rw [eq,mul_zero] at j
    exact z j
  obtain ⟨e,he,hp⟩ := orient (m := 15) u (by omega)
  have ne : e ≠ 0 := by omega
  refine ⟨scale e D,(scale_card ne D).trans c,by simp [scale,ne,u],p.reflect he,hp,?_⟩
  intro h
  have j := (scale_has hd.ne').mpr ((scale_has ne).mp h)
  rw [eq] at j
  exact bad (j.mono s)

end A404152Lean
