import A404152Lean.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Scaling, sign symmetry and the passage to positive integers. -/
namespace A404152Lean
open Finset

def scale (d : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (d * ·)

variable {A B : Finset ℤ} {d : ℤ} {m k : ℕ}

theorem scale_card (hd : d ≠ 0) (A : Finset ℤ) : (scale d A).card = A.card :=
  card_image_of_injective _ (mul_right_injective₀ hd)

theorem scale_sum (hd : d ≠ 0) (A : Finset ℤ) :
    (scale d A).sum id = d * A.sum id := by
  unfold scale
  rw [sum_image (mul_right_injective₀ hd).injOn, mul_sum]
  rfl

theorem scale_sub (s : B ⊆ scale d A) :
    ∃ C ⊆ A, scale d C = B := by
  refine ⟨A.filter (fun x => d*x ∈ B), filter_subset _ _, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (s hy)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

theorem scale_good (hd : d ≠ 0) : Good (scale d A) ↔ Good A := by
  constructor
  · intro g S T s t u v he
    have e := g (image_subset_image s) (image_subset_image t)
      (u.image (d * ·)) (v.image (d * ·))
      (by rw [show (S.image (d * ·)) = scale d S from rfl,
        show (T.image (d * ·)) = scale d T from rfl,scale_sum hd,scale_sum hd,he])
    change (scale d S).card = (scale d T).card at e
    rwa [scale_card hd,scale_card hd] at e
  · intro g S T s t u v he
    obtain ⟨X,x,rfl⟩ := scale_sub s
    obtain ⟨Y,y,rfl⟩ := scale_sub t
    rw [scale_sum hd,scale_sum hd] at he
    rw [scale_card hd,scale_card hd]
    exact g x y (image_nonempty.mp u) (image_nonempty.mp v) (mul_left_cancel₀ hd he)

theorem scale_has (hd : d ≠ 0) : Has (scale d A) k ↔ Has A k := by
  constructor
  · rintro ⟨B,s,b,g⟩
    obtain ⟨C,c,rfl⟩ := scale_sub s
    exact ⟨C,c,(scale_card hd _).symm.trans b,(scale_good hd).mp g⟩
  · rintro ⟨B,s,b,g⟩
    exact ⟨scale d B,image_subset_image s,(scale_card hd _).trans b,(scale_good hd).mpr g⟩

def Positive (A : Finset ℤ) : Prop := ∀ x ∈ A, 0 < x

theorem nonzero_part (e : A.card = m+1) :
    ∃ B ⊆ A, B.card = m ∧ (0 : ℤ) ∉ B := by
  have hle : m ≤ (A.erase 0).card := by
    by_cases h0 : 0 ∈ A
    · rw [card_erase_of_mem h0,e]; omega
    · rw [erase_eq_of_notMem h0,e]; omega
  obtain ⟨B,s,b⟩ := exists_subset_card_eq hle
  exact ⟨B,s.trans (erase_subset _ _),b,fun i => notMem_erase _ _ (s i)⟩

theorem orient (z : (0 : ℤ) ∉ A) (e : 2*m ≤ A.card+1) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ m ≤ ((scale d A).filter (0 < ·)).card := by
  by_cases h : m ≤ (A.filter (0 < ·)).card
  · exact ⟨1,Or.inl rfl,by simpa [scale] using h⟩
  have eq : (scale (-1) A).filter (0 < ·) = scale (-1) (A.filter (fun x => ¬ 0 < x)) := by
    ext y
    simp only [scale,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hp⟩
      exact ⟨x,⟨hx,by simp at hp; omega⟩,rfl⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      have hn : x ≠ 0 := fun he => z (he ▸ hx)
      exact ⟨⟨x,hx,rfl⟩,by simp; omega⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [eq,scale_card (by decide : (-1 : ℤ) ≠ 0)]
  have hsum := card_filter_add_card_filter_not (s := A) (0 < ·)
  omega

theorem positive_reduction (hm : 0 < m)
    (p : ∀ B : Finset ℤ, B.card = m → Positive B → Has B k) : k ≤ h (2*m) := by
  apply le_h.mpr
  intro A e
  obtain ⟨C,c,hc,z⟩ := nonzero_part (m := 2*m-1) (A := A) (by omega)
  obtain ⟨d,hd,b⟩ := orient (m := m) z (by omega)
  obtain ⟨B,s,hB⟩ := exists_subset_card_eq b
  have ne : d ≠ 0 := by omega
  exact ((scale_has ne).mp ((p B hB (fun _ i => (mem_filter.mp (s i)).2)).mono
    (s.trans (filter_subset _ _)))).mono c

end A404152Lean
