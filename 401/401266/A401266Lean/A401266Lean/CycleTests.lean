import A401266Lean.RowConditions

/-! Every genuine configuration passes the one- and two-point tests. A pair of
outside points can contribute at most one extra label to a two-point test. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem two_test (ha : alpha V H ≤ 8) (hs : T ⊆ V) (hx : x ∈ V \ T)
    (hy : y ∈ V \ T) (ne : x ≠ y) (hi : U ∈ targets T (restrict H T) 7)
    (ax : Free (row H T x) U) (ay : Free (row H T y) U) :
    ∃ z ∈ U, tag H x y z := by
  obtain ⟨su,hf,hu⟩ := mem_targets.mp hi
  have cp : ({x,y} : Points).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  have sub : ({x,y} : Points) ⊆ V \ T := insert_subset hx (singleton_subset_iff.mpr hy)
  have dis : Disjoint ({x,y} : Points) U := sdiff_disjoint.mono sub su
  rcases h.mixed_required (h.small_free cp.le) ((free_restrict su).mp hf)
      (sub.trans sdiff_subset) (su.trans hs) dis (by omega) with hit|hit
  · obtain ⟨a,hm,p,hp,sp⟩ := hit
    have he : p ∈ row H T a := mem_row.mpr ⟨sp.trans su,(mem_row.mp hp).2⟩
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact (ax p he sp).elim
    · exact (ay p he sp).elim
  · obtain ⟨z,hz,p,hp,sp⟩ := hit
    have eq := eq_of_subset_of_card_le sp (by rw [cp,(mem_row.mp hp).2.1])
    subst p
    exact ⟨z,hz,(mem_row.mp hp).2.2⟩

theorem cycle_tests (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (hs : T ⊆ V) (hq : deficient23 V H ⊆ T) :
    let S := V \ T
    Rows15.Checks T (restrict H T) S (paired (unused (restrict H S) S))
      (row H T) (tag H) := by
  let S := V \ T
  have hf : S ⊆ fullPoints V H := complement_full hq
  refine ⟨fun _ hx => h.link_feasible ha hs hx,?_,?_,
    fun _ hx _ _ ne => h.rows_disjoint (mem_sdiff.mp hx).2 ne,
    fun _ hx _ hy hn _ hi => h.two_test ha hs hx hy hn hi⟩
  · intro a hA b hB ne
    constructor
    · intro he
      obtain ⟨z,hz,hm⟩ := h.leave_tag he.2 (h.full_pairs hv hf)
      exact ⟨z,hz,(mem_row.mp hm).2.2⟩
    · rintro ⟨z,hz,hm⟩
      have p : ({a,b} : Points) ∈ row H S z := mem_row.mpr
        ⟨insert_subset hA (singleton_subset_iff.mpr hB),card_eq_two.mpr ⟨_,_,ne,rfl⟩,hm⟩
      exact ⟨ne,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(mem_row.mp p).1,(mem_row.mp p).2.1⟩,
        (h.row_unused (fun hzs => (mem_sdiff.mp hzs).2 hz) p).2⟩⟩
  · intro a hA z hz
    have used (w : ℕ) (hw : w ∈ T) : w ∈ neighbors H V a := by
      have ne : w ≠ a := fun e => (mem_sdiff.mp hA).2 (e ▸ hw)
      exact (h.neighbor_iff ne).mpr (h.full_used hv (hf hA) (hs hw) ne)
    rw [← h.omission_tag hA used hz,omitted,mem_sdiff]
    exact ⟨fun hn => ⟨hz,hn⟩,And.right⟩

end System

end A401266Lean
