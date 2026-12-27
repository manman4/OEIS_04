import A404152Lean.Parity
import Mathlib.Data.Int.Interval

/-! Bounds and completeness of the last extension step. The interval
for new entries is derived from a positive five-set in the representative. -/
namespace A404152Lean
open Finset
variable {A P B U : Finset ℤ} {m x : ℤ}

theorem Normalized.stuck (r : Normalized A) (s : U ⊆ A) (c : U.card = 5)
    (i : x ∈ A) (n : x ∉ U) : ¬ Good (insert x U) :=
  fun g => r.bad ⟨_,insert_subset_iff.mpr ⟨i,s⟩,by rw [card_insert_of_notMem n,c],g⟩

theorem Normalized.scale_one (r : Normalized A) (hm : 0 < m)
    (s : scale m U ⊆ A) (p : Positive U) (c : U.card = 5) (g : Good U) : m = 1 := by
  have pm : Positive (scale m U) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact Int.mul_pos hm (p z hz)
  have dv : ∀ y ∈ scale m U, m ∣ y := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact dvd_mul_right _ _
  apply r.prim m hm
  intro y hy
  by_cases i : y ∈ scale m U
  · exact dv y i
  · exact ((scale_good hm.ne').mpr g).new_dvd pm
      (r.stuck s ((scale_card hm.ne' U).trans c) hy i) dv

theorem Normalized.bound (r : Normalized A) (s : U ⊆ A) (p : Positive U)
    (c : U.card = 5) (g : Good U) (i : x ∈ A) : |x| ≤ U.sum id := by
  by_cases u : x ∈ U
  · have le := (p.sum_bounds (singleton_subset_iff.mpr u)).2
    simpa [abs_of_pos (p x u)] using le
  · exact g.new_bound p (r.stuck s c i u)

noncomputable def sums5 (P : Finset ℤ) : Finset ℤ := by
  classical
  exact ((P.powersetCard 5).filter Good).image (fun B => B.sum id)

noncomputable def limit (P : Finset ℤ) : ℤ :=
  (insert 129 (sums5 P)).min' (insert_nonempty _ _)

theorem limit_spec (b : limit P ≤ 128) :
    (∃ U ⊆ P, U.card = 5 ∧ Good U ∧ U.sum id = limit P) ∧
    ∀ U ⊆ P, U.card = 5 → Good U → limit P ≤ U.sum id := by
  classical
  constructor
  · have i : limit P ∈ insert 129 (sums5 P) := min'_mem _ _
    have j := (mem_insert.mp i).resolve_left (by omega)
    unfold sums5 at j
    obtain ⟨V,hV,e⟩ := mem_image.mp j
    obtain ⟨m,g⟩ := mem_filter.mp hV
    exact ⟨V,(mem_powersetCard.mp m).1,(mem_powersetCard.mp m).2,g,e⟩
  · intro V v c g
    apply min'_le
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨V,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨v,c⟩,g⟩,rfl⟩

theorem Normalized.from_ray (r : Normalized A) (hm : 0 < m)
    (s : scale m P ⊆ A) (p : Positive P) (b : limit P ≤ 128) :
    m = 1 ∧ P ⊆ A ∧ ∀ x ∈ A, |x| ≤ limit P := by
  obtain ⟨⟨V,v,c,g,e⟩,_⟩ := limit_spec b
  have one := r.scale_one hm ((image_subset_image v).trans s) (p.subset v) c g
  have sub : P ⊆ A := by simpa [scale,one] using s
  exact ⟨one,sub,fun _ i => e ▸ r.bound (v.trans sub) (p.subset v) c g i⟩

def Allowed (A : Finset ℤ) (x : ℤ) : Prop :=
  ∀ U ∈ A.powersetCard 5, ¬ Good (insert x U)

theorem allowed_iff (bad : ¬ Has A 6) (n : x ∉ A) :
    Allowed A x ↔ ¬ Has (insert x A) 6 := by
  constructor
  · rintro ok ⟨V,s,c,g⟩
    by_cases i : x ∈ V
    · have sub : V.erase x ⊆ A := fun y hy =>
        (mem_insert.mp (s (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
      exact ok _ (mem_powersetCard.mpr ⟨sub,by rw [card_erase_of_mem i,c]⟩)
        (by rwa [insert_erase i])
    · exact bad ⟨V,fun y hy => (mem_insert.mp (s hy)).resolve_left
        (fun e => i (e ▸ hy)),c,g⟩
  · intro no V i g
    obtain ⟨v,c⟩ := mem_powersetCard.mp i
    have nx : x ∉ V := fun j => n (v j)
    exact no ⟨_,insert_subset_insert x v,by rw [card_insert_of_notMem nx,c],g⟩

noncomputable def choices (P : Finset ℤ) : Finset ℤ := by
  classical
  exact (Icc (-limit P) (limit P)).filter (fun x => x ≠ 0 ∧ x ∉ P ∧ Allowed P x)

theorem Normalized.in_choices (r : Normalized A) (s : P ⊆ A)
    (b : ∀ x ∈ A, |x| ≤ limit P) : A ⊆ P ∪ choices P := by
  classical
  intro y hy
  by_cases i : y ∈ P
  · exact mem_union_left _ i
  have ok : Allowed P y := (allowed_iff (fun h => r.bad (h.mono s)) i).mpr
    (fun h => r.bad (h.mono (insert_subset_iff.mpr ⟨hy,s⟩)))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (b y hy)),
    fun e => r.nz (e ▸ hy),i,ok⟩)

end A404152Lean
