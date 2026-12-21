import A401266Lean.TenNames

/-! The five free pairs and the two fixed labels transport to every copy of the model. When the first endpoint lies in the added triple, the allowed positions for the other endpoint are read from the internal blocks. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace TenModel
variable {e : ℕ → ℕ}
namespace Names
variable (n : Names H X D e) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include n

theorem holes_eq : unused (restrict H X) (X \ D) = rename e holes := by
  rw [← free_pairs.1]
  ext p
  constructor
  · intro hp
    obtain ⟨m,f⟩ := mem_filter.mp hp
    obtain ⟨sub,num⟩ := mem_powersetCard.mp m
    rw [← n.outside] at sub
    obtain ⟨q,sq,rfl⟩ := subset_image_iff.mp sub
    rw [card_image_of_injective _ n.inj] at num
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sq,num⟩,
      by
        intro t ht st
        obtain ⟨r,hr,sr⟩ := n.occupied.mpr ⟨t,ht,st⟩
        exact f r hr sr⟩,rfl⟩
  · intro hp
    obtain ⟨q,m,rfl⟩ := mem_image.mp hp
    obtain ⟨u,f⟩ := mem_filter.mp m
    obtain ⟨sub,num⟩ := mem_powersetCard.mp u
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by rw [← n.outside]; exact image_mono e sub,
      by rw [card_image_of_injective _ n.inj,num]⟩,?_⟩
    intro t ht st
    obtain ⟨r,hr,sr⟩ := n.occupied.mp ⟨t,ht,st⟩
    exact f r hr sr

theorem fixed : ({e 8,e 10} : Points) ∈ row H (X \ D) (e 1) ∧
    ({e 9,e 10} : Points) ∈ row H (X \ D) (e 2) := by
  have move (p : Points) (i : ℕ) (hp : p ∈ row blocks outer i) :
      p.image e ∈ row H (X \ D) (e i) := by
    obtain ⟨sp,sz,ht⟩ := mem_row.mp hp
    have he : (insert i p).image e ∈ restrict H X := by
      rw [← n.triples]; exact mem_image_of_mem _ ht
    rw [image_insert] at he
    exact mem_row.mpr ⟨by rw [← n.outside]; exact image_mono e sp,
      by rw [card_image_of_injective _ n.inj,sz],(mem_restrict.mp he).1⟩
  constructor
  · simpa using move {8,10} 1 (by decide +kernel)
  · simpa using move {9,10} 2 (by decide +kernel)

include s
theorem location (out : d ∈ X \ D) {i : ℕ} (eq : c = e i) :
    ∃ j ∈ outer, d = e j ∧ (i = 1 → j ∉ ({8,10} : Points)) := by
  rw [← n.outside] at out
  obtain ⟨j,hj,hje⟩ := mem_image.mp out
  refine ⟨j,hj,hje.symm,?_⟩
  intro one
  subst i
  have m : j ∈ outer.filter (fun j => ∀ t ∈ blocks, ¬ ({1,j} : Points) ⊆ t) := by
    refine mem_filter.mpr ⟨hj,?_⟩
    intro t ht st
    obtain ⟨r,hr,sr⟩ := n.occupied.mpr ⟨t,ht,st⟩
    apply (mem_filter.mp s.opposite).2 r (mem_restrict.mp hr).1
    simpa [eq,hje] using sr
  rw [positions.2.1] at m
  exact (mem_sdiff.mp m).2

end Names
end TenModel

end A401266Lean
