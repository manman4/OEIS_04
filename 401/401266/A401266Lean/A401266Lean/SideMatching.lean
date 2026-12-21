import A401266Lean.SideLabels

/-! For a point outside the core, remove the globally missing partners and the labels on its incident outside pairs. The remaining points are precisely the support of its matching. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem remaining_iff {z : ℕ} (hx : x ∈ V \ T) (hz : z ∈ T) :
    z ∈ (row H T x).biUnion id ↔ z ∈ neighbors H V x ∧
      ¬ ∃ p ∈ row H (V \ T) z, x ∈ p := by
  have ne : z ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hz)
  constructor
  · intro hm
    obtain ⟨q,hq,zq⟩ := mem_biUnion.mp hm
    refine ⟨(h.neighbor_iff ne).mpr ⟨_,(mem_row.mp hq).2.2,mem_insert_self _ _,
      mem_insert_of_mem zq⟩,?_⟩
    rintro ⟨p,hp,xp⟩
    exact h.label_not_endpoint sdiff_disjoint hz hp xp hq zq
  · rintro ⟨use,unlabelled⟩
    obtain ⟨t,ht,xt,zt⟩ := (h.neighbor_iff ne).mp use
    by_cases inside : t.erase x ⊆ T
    · exact mem_biUnion.mpr ⟨_,mem_row.mpr ⟨inside,by rw [card_erase_of_mem xt,h.triple _ ht],
        by rwa [insert_erase xt]⟩,mem_erase.mpr ⟨ne,zt⟩⟩
    obtain ⟨w,hw⟩ := sdiff_nonempty.mpr inside
    obtain ⟨we,wn⟩ := mem_sdiff.mp hw
    obtain ⟨wx,wt⟩ := mem_erase.mp we
    have wz : w ≠ z := fun e => wn (e.symm ▸ hz)
    have xt' := mem_erase.mpr ⟨ne.symm,xt⟩
    have two : (t.erase z).card = 2 := by rw [card_erase_of_mem zt,h.triple _ ht]
    have eq : ({w,x} : Points) = t.erase z := eq_of_subset_of_card_le
      (insert_subset (mem_erase.mpr ⟨wz,wt⟩) (singleton_subset_iff.mpr xt'))
      (by rw [two,card_eq_two.mpr ⟨_,_,wx,rfl⟩])
    apply False.elim
    apply unlabelled
    refine ⟨t.erase z,mem_row.mpr ⟨?_,two,by rwa [insert_erase zt]⟩,xt'⟩
    rw [← eq]
    exact insert_subset (mem_sdiff.mpr ⟨h.inside _ ht wt,wn⟩) (singleton_subset_iff.mpr hx)

end System

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h

theorem meets_right (hd : D ∈ restrict H X) (hx : x ∈ X \ D)
    (hp : U ∈ row H (coreSet a b Y D) x) : (U ∩ Y).Nonempty := by
  by_contra empty
  obtain ⟨sub,sz,ht⟩ := mem_row.mp hp
  have left : insert x U ⊆ base a b X := by
    refine insert_subset (mem_insert_of_mem (mem_insert_of_mem (sdiff_subset hx))) ?_
    intro y hy
    have hn : y ∉ Y := fun e => empty ⟨y,mem_inter.mpr ⟨hy,e⟩⟩
    have hm := sub hy
    have sy := (mem_restrict.mp hd).2
    simp only [coreSet,mem_union,base,mem_insert] at hm ⊢
    grind
  have m := mem_restrict.mpr ⟨ht,left⟩
  rw [(show Oriented V H a b c d Y X from Or.inr s).base_blocks h] at m
  have ud : U ⊆ D := by
    intro y hy
    have yx := (mem_restrict.mp m).2 (mem_insert_of_mem hy)
    have hn : y ∉ base a b Y := by
      rw [(show Oriented V H a b c d X Y from Or.inl s).base_eq]; simp [yx]
    exact (mem_union.mp (sub hy)).resolve_left hn
  have er : U ∈ row H D x := mem_row.mpr ⟨ud,sz,ht⟩
  exact (h.row_unused (mem_sdiff.mp hx).2 er).2 D
    (mem_restrict.mpr ⟨(mem_restrict.mp hd).1,Subset.refl _⟩) ud

end Sides

end A401266Lean
