import A404254Lean.TypeOnce
import A404254Lean.TwoHeavy
import A404254Lean.TwentyOne

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v)
include h

theorem heavyBound (n : C.card = 4) (mx : x ∈ R) :
    ((G.miss R x).filter fun y => (G.nbr C y).card = 3).card ≤ 4 := by
  let B := (G.miss R x).filter fun y => (G.nbr C y).card = 3
  have sel (y' : ℕ) (m : y' ∈ B) : ∃ i ∈ C, G.nbr C y' = C.erase i := by
    obtain ⟨b',d⟩ := mem_filter.mp m
    exact h.threeLinkType n (mem_filter.mp b').1 d
  let F' := fun l => if m : l ∈ B then (sel l m).choose else 0
  have spec {l : ℕ} (m : l ∈ B) : F' l ∈ C ∧ G.nbr C l = C.erase (F' l) := by
    simpa only [F',dif_pos m] using (sel l m).choose_spec
  have inj : Set.InjOn F' B := by
    intro l ml r mr e
    apply h.typeOnce n mx (mem_filter.mp (show l ∈ B from ml)).1
      (mem_filter.mp (show r ∈ B from mr)).1 (spec ml).1 (spec ml).2
    rw [e]
    exact (spec mr).2
  have sub : B.image F' ⊆ C := by
    intro l ml
    obtain ⟨r,mr,rfl⟩ := mem_image.mp ml
    exact (spec mr).1
  have d := card_le_card sub
  rw [card_image_of_injOn inj,n] at d
  exact d

theorem lightUniversal (n : C.card = 4) (mx : x ∈ R) (my : y ∈ G.miss R x)
    (m : (G.nbr C y).card ≠ 3) (mz : z ∈ G.miss R x) (d : y ≠ z) : G.adj y z := by
  obtain ⟨ry,dy,ny⟩ := mem_filter.mp my
  obtain ⟨rz,dz,nz⟩ := mem_filter.mp mz
  by_contra e
  have l := h.linkTwo n ry mx rz ⟨dy,fun a' => ny (G.symm a')⟩ ⟨d,e⟩ ⟨dz.symm,nz⟩
  have k' := h.linkSmall ry
  exact h.noTwoLink n ry (by omega)

end FarPair

end A404254Lean.Graph
