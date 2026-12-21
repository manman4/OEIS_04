import A401266Lean.Isolated

/-! A deletion that isolates a block must hit every other block
meeting it. At most two points can do this unless it was isolated already. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

noncomputable def isolators (V : Points) (H : Family) (T : Points) : Points := by
  classical
  exact V.filter fun x => Isolated (restrict H (V.erase x)) T

theorem mem_isolators : x ∈ isolators V H T ↔ x ∈ V ∧ Isolated (restrict H (V.erase x)) T := by
  classical
  exact mem_filter

def lowPoints (V : Points) (H : Family) := V.filter (fun y => degree H y ≤ 2)

namespace System
variable (h : System V H)
include h

theorem hits_other (hx : x ∈ isolators V H T) (hu : U ∈ H)
    (hne : U ≠ T) (ha : y ∈ T) (hb : y ∈ U) : x ∈ U := by
  by_contra hn
  have hm : U ∈ restrict H (V.erase x) := mem_restrict.mpr ⟨hu,fun z hz =>
    mem_erase.mpr ⟨fun eq => hn (eq ▸ hz),h.inside _ hu hz⟩⟩
  exact disjoint_left.mp ((mem_isolators.mp hx).2.2 U hm hne) ha hb

theorem isolator_cap (ht : T ∈ H) (hn : ¬ Isolated H T) :
    (isolators V H T).card ≤ 2 := by
  have hh : ¬ ∀ U ∈ H, U ≠ T → Disjoint T U := fun hi => hn ⟨ht,hi⟩
  push Not at hh
  obtain ⟨U,hu,hne,hd⟩ := hh
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hd
  have sub : isolators V H T ⊆ U.erase a := by
    intro x hx
    have hne' := (mem_erase.mp ((mem_restrict.mp (mem_isolators.mp hx).2.1).2 ha)).1
    exact mem_erase.mpr ⟨hne'.symm,h.hits_other hx hu hne ha hb⟩
  have := card_le_card sub
  rwa [card_erase_of_mem hb,h.triple _ hu] at this

theorem isolated_low (hx : x ∈ isolators V H T) : T ⊆ lowPoints V H := by
  intro y hy
  have hi := (mem_isolators.mp hx).2
  obtain ⟨hn,hv⟩ := mem_erase.mp ((mem_restrict.mp hi.1).2 hy)
  have hd := h.degree_erase hn
  rw [hi.one hy] at hd
  exact mem_filter.mpr ⟨hv,by split at hd <;> omega⟩

theorem isolated_disjoint (hx : x ∈ isolators V H T) (hd : 3 ≤ degree H x)
    (hy : y ∈ isolators V H U) (hne : T ≠ U) : Disjoint T U := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  have hm := h.hits_other hx (mem_restrict.mp (mem_isolators.mp hy).2.1).1 hne.symm ha hb
  have := (mem_filter.mp (h.isolated_low hy hm)).2
  omega

theorem isolation_count {X : Points} (hn : ∀ T ∈ H, ¬ Isolated H T)
    (hd : ∀ x ∈ X, 3 ≤ degree H x)
    (hi : ∀ x ∈ X, ∃ T, x ∈ isolators V H T) :
    3 * X.card ≤ 2 * (lowPoints V H).card := by
  classical
  let A := H.filter (fun T => ∃ x ∈ X, x ∈ isolators V H T)
  have sub : X ⊆ A.biUnion (isolators V H) := by
    intro x hx
    obtain ⟨T,ht⟩ := hi x hx
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨(mem_restrict.mp (mem_isolators.mp ht).2.1).1,x,hx,ht⟩,ht⟩
  have dis : (A : Set Points).PairwiseDisjoint id := by
    intro T ht U hu hne
    obtain ⟨x,hx,ht⟩ := (mem_filter.mp ht).2
    obtain ⟨y,_,hu⟩ := (mem_filter.mp hu).2
    exact h.isolated_disjoint ht (hd _ hx) hu hne
  have low : A.biUnion id ⊆ lowPoints V H := by
    intro y hy
    obtain ⟨T,ht,hy⟩ := mem_biUnion.mp hy
    obtain ⟨x,_,hx⟩ := (mem_filter.mp ht).2
    exact h.isolated_low hx hy
  have upper := (card_le_card sub).trans card_biUnion_le
  have cap : ∀ T ∈ A, (isolators V H T).card ≤ 2 :=
    fun T ht => h.isolator_cap (mem_filter.mp ht).1 (hn T (mem_filter.mp ht).1)
  have le := upper.trans (sum_le_sum cap)
  rw [sum_const_nat (m:=2) (fun _ _ => rfl)] at le
  have hh := card_le_card low
  have size : ∀ T ∈ A, (id T).card = 3 := fun _ ht => h.triple _ (mem_filter.mp ht).1
  rw [card_biUnion dis,sum_const_nat size] at hh
  omega

end System

end A401266Lean
