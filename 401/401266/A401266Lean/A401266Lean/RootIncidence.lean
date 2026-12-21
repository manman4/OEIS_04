import A401266Lean.CoreCover

/-! Every used pair from a side point to a root is completed in the opposite side. An edge of a base row cannot contain both roots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem PairsOn.degree_at {M : Family} (g : PairsOn V M) (z : ℕ) :
    degree M z = if z ∈ M.biUnion id then 1 else 0 := by
  unfold degree
  split
  · next use =>
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp use
    refine card_eq_one.mpr ⟨p,?_⟩
    ext q
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hq,hz'⟩
      by_contra ne
      exact disjoint_left.mp (g.sep hp hq (Ne.symm ne)) hz hz'
    · rintro rfl; exact ⟨hp,hz⟩
  · next miss =>
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun q hq =>
      miss (mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩))

namespace Oriented
variable (o : Oriented V H a b c d A C) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include o
theorem root_away (hx : x ∈ A) : x ∉ ({a,b} : Points) := (mem_sdiff.mp (o.sub hx)).2

theorem root_edge (hp : T ∈ row H (base a b C) x) : ¬ ({a,b} : Points) ⊆ T :=
  fun sub => (mem_filter.mp o.frame.edge).2 _ (mem_row.mp hp).2.2 (sub.trans (subset_insert _ _))

include h

theorem root_partner (hx : x ∈ A) (hy : y ∈ ({a,b} : Points)) :
    y ∈ (row H (base a b C) x).biUnion id ↔ y ∈ neighbors H V x := by
  have ne : y ≠ x := fun e => o.root_away hx (e ▸ hy)
  rw [h.neighbor_iff ne]
  constructor
  · intro hm
    obtain ⟨p,hp,yp⟩ := mem_biUnion.mp hm
    exact ⟨_,(mem_row.mp hp).2.2,mem_insert_self _ _,mem_insert_of_mem yp⟩
  rintro ⟨t,ht,xt,yt⟩
  have ny : y ∉ A := fun ya => o.root_away ya hy
  have hit : ¬ t ⊆ base a b A := by
    intro sub
    have mem := mem_restrict.mpr ⟨ht,sub⟩
    rw [o.flip.base_blocks h] at mem
    exact ny ((mem_restrict.mp mem).2 yt)
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr hit
  obtain ⟨zt,zn⟩ := mem_sdiff.mp hz
  rw [o.flip.base_eq] at zn
  have zc : z ∈ C := by by_contra nz; exact zn (mem_sdiff.mpr ⟨h.inside _ ht zt,nz⟩)
  have zy : z ≠ y := fun e => o.flip.root_away zc (e.symm ▸ hy)
  have zx : z ≠ x := fun e => disjoint_left.mp o.dis hx (e ▸ zc)
  have he : insert x ({y,z} : Points) = t :=
    eq_of_subset_of_card_le (insert_subset xt (insert_subset yt (singleton_subset_iff.mpr zt)))
      (by rw [card_insert_of_notMem (by simp [ne.symm,zx.symm]),card_eq_two.mpr ⟨_,_,zy.symm,rfl⟩,
        h.triple _ ht])
  have yb : y ∈ base a b C := by
    rw [o.base_eq]; exact mem_sdiff.mpr ⟨o.frame.sub hy,ny⟩
  exact mem_biUnion.mpr ⟨{y,z},mem_row.mpr ⟨insert_subset yb
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem zc))),
    card_eq_two.mpr ⟨_,_,zy.symm,rfl⟩,by rwa [he]⟩,mem_insert_self _ _⟩

end Oriented

end A401266Lean
