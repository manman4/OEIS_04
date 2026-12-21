import A401266Lean.RouteEncoding

/-! An admissible table is obtained by renaming only the five core points outside X. A simultaneous column exchange and either row exchange preserve the required route. Row exchanges are used only within equal degree classes. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch
variable {i j u : ℕ} {code : ℕ → ℕ} {tail : Family → List ℕ} {t : Table}

structure Slots (T X : Points) (a b i j u : ℕ) : Prop where
  aOut : a ∈ T \ X
  bOut : b ∈ T \ X
  left : i ∈ T \ base a b X
  middle : j ∈ T \ base a b X
  right : u ∈ T \ base a b X
  ij : i ≠ j
  iu : i ≠ u
  ju : j ≠ u

def Admits (T X : Points) (G : Family) (R : Points) (E : Family)
    (a b i j u : ℕ) (code : ℕ → ℕ) (tail : Family → List ℕ) (t : Table) : Prop :=
  ∃ f : Equiv.Perm ℕ, T.image f = T ∧ (∀ x ∈ X, f x = x) ∧
    (∃ r, Test T X (rename f G) R E r) ∧
    Encodes (rename f G) X a b i code tail t.u ∧
    Encodes (rename f G) X a b j code tail t.v ∧
    Encodes (rename f G) X a b u code tail t.w

theorem exchange_core {r : ℕ → Family} {f : Equiv.Perm ℕ}
    (ft : T.image f = T) (fx : ∀ z ∈ X, f z = z) (ok : Test T X (rename f G) R E r)
    (hx : x ∈ T \ X) (hy : y ∈ T \ X) :
    let g := f.trans (Equiv.swap x y)
    T.image g = T ∧ (∀ z ∈ X, g z = z) ∧ (∃ w, Test T X (rename g G) R E w) ∧
      rename g G = rename (Equiv.swap x y) (rename f G) := by
  have eq : rename (f.trans (Equiv.swap x y)) G = rename (Equiv.swap x y) (rename f G) := by
    simp only [rename,image_image,Function.comp_def]
    rfl
  refine ⟨?_,?_,?_,eq⟩
  · change T.image ((Equiv.swap x y) ∘ f) = T
    rw [← image_image,ft,swap_inside (sdiff_subset hx) (sdiff_subset hy)]
  · intro z hz
    rw [Equiv.trans_apply,fx z hz]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => (mem_sdiff.mp hx).2 (e ▸ hz))
      (fun e => (mem_sdiff.mp hy).2 (e ▸ hz))
  · rw [eq]; exact ⟨_,ok.swap hx hy⟩

namespace Admits
variable (m : Admits T X G R E a b i j u code tail t) (s : Slots T X a b i j u)
include m s

theorem flip : Admits T X G R E a b i j u code tail t.flip := by
  obtain ⟨f,ft,fx,⟨r,ok⟩,p,q,w⟩ := m
  obtain ⟨gt,gx,good,eq⟩ := exchange_core ft fx ok s.aOut s.bOut
  have off (z : ℕ) (hz : z ∈ T \ base a b X) : z ∉ ({a,b} : Points) :=
    fun hm => (mem_sdiff.mp hz).2 (by simp [base] at hm ⊢; tauto)
  have na := (mem_sdiff.mp s.aOut).2
  have nb := (mem_sdiff.mp s.bOut).2
  refine ⟨_,gt,gx,good,?_⟩
  rw [eq]
  exact ⟨p.flip na nb (off _ s.left),q.flip na nb (off _ s.middle),w.flip na nb (off _ s.right)⟩

theorem front : Admits T X G R E a b i j u code tail t.front := by
  obtain ⟨f,ft,fx,⟨r,ok⟩,p,q,w⟩ := m
  have sub : T \ base a b X ⊆ T \ X :=
    sdiff_subset_sdiff (Subset.refl _) (fun _ m => mem_insert_of_mem (mem_insert_of_mem m))
  obtain ⟨gt,gx,good,eq⟩ := exchange_core ft fx ok (sub s.left) (sub s.middle)
  have ni := (mem_sdiff.mp s.left).2
  have nj := (mem_sdiff.mp s.middle).2
  refine ⟨_,gt,gx,good,?_⟩
  rw [eq]
  exact ⟨by simpa [Table.front] using q.swap ni nj,by simpa [Table.front] using p.swap ni nj,
    by simpa [Table.front,Equiv.swap_apply_of_ne_of_ne s.iu.symm s.ju.symm] using w.swap ni nj⟩

theorem back : Admits T X G R E a b i j u code tail t.back := by
  obtain ⟨f,ft,fx,⟨r,ok⟩,p,q,w⟩ := m
  have sub : T \ base a b X ⊆ T \ X :=
    sdiff_subset_sdiff (Subset.refl _) (fun _ m => mem_insert_of_mem (mem_insert_of_mem m))
  obtain ⟨gt,gx,good,eq⟩ := exchange_core ft fx ok (sub s.middle) (sub s.right)
  have nj := (mem_sdiff.mp s.middle).2
  have nu := (mem_sdiff.mp s.right).2
  refine ⟨_,gt,gx,good,?_⟩
  rw [eq]
  exact ⟨by simpa [Table.back,Equiv.swap_apply_of_ne_of_ne s.ij s.iu] using p.swap nj nu,
    by simpa [Table.back] using w.swap nj nu,by simpa [Table.back] using q.swap nj nu⟩

end Admits
end SevenRoutes

end A401266Lean
