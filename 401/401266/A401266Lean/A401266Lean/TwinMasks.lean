import A401266Lean.AnchorTargets

/-! The core has 54 unused pairs, of which the pair of anchors is unavailable. The independence recurrence only needs blocks whose least element is the new point. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem free_minimum (hx : x ∈ T) (low : ∀ y ∈ T, x ≤ y) :
    Free H T ↔ Free H (T.erase x) ∧
      ∀ t ∈ H, x ∈ t → (∀ y ∈ t, x ≤ y) → ¬ t.erase x ⊆ T := by
  constructor
  · intro f
    refine ⟨f.subset (erase_subset _ _),?_⟩
    intro t ht xt _ sub
    apply f t ht
    rw [← insert_erase xt]
    exact insert_subset hx sub
  · rintro ⟨f,g⟩ t ht st
    by_cases m : x ∈ t
    · exact g t ht m (fun _ e => low _ (st e)) ((erase_subset _ _).trans st)
    · exact f t ht fun y e => mem_erase.mpr ⟨fun eq => m (eq ▸ e),st e⟩


variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h hv hc cx
theorem mask_size :
    let T := coreSet a b X D
    let E := (unused (restrict H T) T).erase {a,b}
    E.card = 53 ∧ ∀ w ∈ Y \ D, row H T w ⊆ E := by
  obtain ⟨sz,ct⟩ := g.core_size s h hv hc cx
  have count := (h.restrictTo (coreSet a b X D)).pair_count
  rw [sz,ct,show Nat.choose 16 2 = 120 by decide] at count
  have avoid := (mem_filter.mp s.edge).2
  have mem : ({a,b} : Points) ∈ unused (restrict H (coreSet a b X D)) (coreSet a b X D) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (by simp [coreSet,base])
      (singleton_subset_iff.mpr (by simp [coreSet,base])),card_eq_two.mpr ⟨_,_,s.ne,rfl⟩⟩,
      fun _ he => avoid _ (mem_restrict.mp he).1⟩
  refine ⟨by rw [card_erase_of_mem mem]; omega,?_⟩
  intro w hw p hp
  have o : Oriented V H a b c d Y X := Or.inr s
  have out : w ∈ V \ coreSet a b X D := by rw [o.outside]; exact hw
  obtain ⟨sub,sz',t⟩ := mem_row.mp hp
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz'⟩,
    (h.row_unused (mem_sdiff.mp out).2 hp).2⟩⟩
  rintro rfl
  exact avoid _ t (subset_insert _ _)

theorem hole_pool :
    9 ≤ (X.filter fun u => 4 ≤ degree (restrict H (coreSet a b X D)) u).card := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have sub : X \ ({c,d} : Points) ⊆ X.filter (fun u =>
      4 ≤ degree (restrict H (coreSet a b X D)) u) := by
    intro u hu
    obtain ⟨m,n⟩ := mem_sdiff.mp hu
    obtain ⟨lo,_,crit⟩ := o.core_degree h hv hc g.iso.1 m
    have neq := mt (crit (g.core_size s h hv hc cx).1) n
    exact mem_filter.mpr ⟨m,by omega⟩
  have cnt := card_le_card sub
  rw [card_sdiff_of_subset s.ends,s.cx,(mem_powersetCard.mp (mem_filter.mp s.opposite).1).2] at cnt
  exact cnt

end TwinGroups

end A401266Lean
