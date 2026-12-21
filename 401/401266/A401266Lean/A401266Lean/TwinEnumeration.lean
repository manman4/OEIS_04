import A401266Lean.TwinMasks

/-! The six peripheral rows are distinct. In any injective indexing of the candidate rows, each group has a least index and two later indices. Disjoint unions test all cross pairs at once. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem disjoint_group_edges (r : ℕ → Family) :
    Disjoint (X.biUnion r) (Y.biUnion r) ↔
      ∀ i ∈ X, ∀ j ∈ Y, Disjoint (r i) (r j) := by
  constructor
  · intro dis i hi j hj
    exact dis.mono (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩) (fun p hp => mem_biUnion.mpr ⟨j,hj,hp⟩)
  · intro dis
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i,hi,pi⟩ := mem_biUnion.mp hp
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (dis i hi j hj) pi pj


variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h hv hc cx

theorem near_rows :
    let r := row H (coreSet a b X D)
    Set.InjOn r (P ∪ Q : Points) ∧ ((P ∪ Q).image r).card = 6 := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have inj : Set.InjOn (row H (coreSet a b X D)) (P ∪ Q : Points) := by
    intro i hi j _ eq
    have hm : i ∈ P ∪ Q := hi
    have out : i ∈ V \ coreSet a b X D := by
      rw [o.outside]; exact (mem_erase.mp (g.union ▸ hm : i ∈ (Y \ D).erase z)).2
    by_contra ne
    have ns := ((g.outer_sizes s h hv hc cx).2 i hm).1
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (row H (coreSet a b X D) i).card)
    exact disjoint_left.mp (h.rows_disjoint (mem_sdiff.mp out).2 ne) hp (eq ▸ hp)
  refine ⟨inj,?_⟩
  rw [card_image_of_injOn inj,card_union_of_disjoint g.sep,
    h.triple _ (mem_restrict.mp (mem_restrict.mp g.left).1).1,
    h.triple _ (mem_restrict.mp (mem_restrict.mp g.right).1).1]

theorem ordered_groups (ha : alpha V H ≤ 8) (idx : Family → ℕ)
    (inj : Set.InjOn idx ((P ∪ Q).image (row H (coreSet a b X D)))) :
    let T := coreSet a b X D
    let r := row H T
    Disjoint (P.biUnion r) (Q.biUnion r) ∧
    ∀ R ∈ ({P,Q} : Family), ∃ i j k, R = {i,j,k} ∧
      idx (r i) < idx (r j) ∧ idx (r j) < idx (r k) ∧
      CompatibleRows H T i j ∧ CompatibleRows H T i k ∧ CompatibleRows H T j k := by
  obtain ⟨_,same,cross⟩ := g.compatibility s h ha
  refine ⟨(disjoint_group_edges _).mpr cross,?_⟩
  intro R hr
  have sub : R ⊆ P ∪ Q := by
    rcases mem_insert.mp hr with e|e
    · rw [e]; exact subset_union_left
    · rw [mem_singleton.mp e]; exact subset_union_right
  have hc3 : R.card = 3 := by
    have m : R ∈ restrict (restrict H Y) (Y \ D) := by
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact g.left
      · exact g.right
    exact h.triple _ (mem_restrict.mp (mem_restrict.mp m).1).1
  have fi : Set.InjOn (fun i => idx (row H (coreSet a b X D) i)) R := by
    intro i hi j hj eq
    exact (g.near_rows s h hv hc cx).1 (sub hi) (sub hj)
      (inj (mem_image_of_mem _ (sub hi)) (mem_image_of_mem _ (sub hj)) eq)
  obtain ⟨i,j,k,e,ij,jk⟩ := order_three hc3 _ fi
  have hi : i ∈ R := by rw [e]; simp
  have hj : j ∈ R := by rw [e]; simp
  have hk : k ∈ R := by rw [e]; simp
  exact ⟨i,j,k,e,ij,jk,same R hr _ hi _ hj (fun e => by subst j; exact lt_irrefl _ ij),
    same R hr _ hi _ hk (fun e => by subst k; exact lt_irrefl _ (lt_trans ij jk)),
    same R hr _ hj _ hk (fun e => by subst k; exact lt_irrefl _ jk)⟩

end TwinGroups

end A401266Lean
