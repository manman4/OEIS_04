import A401266Lean.TwentySix

/-! Exact incidence counts, the two perfect links at equality, and the degrees of the exceptional points after a swap. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {M : Family} {S W D P : Points} {b : ℕ}

open scoped Classical

theorem Layout.triple_cases (g : Layout W U M) (tw : T ⊆ W) (tc : T.card = 3) :
    (selections W U M T).card * 8 =
      if _ : Free M T then (selections W U M ∅).card * 2 ^ (T ∩ U).card else 0 := by
  split
  · rename_i fr
    rw [← g.weight tw fr,Nat.mul_assoc,← pow_add,card_sdiff_add_card_inter,tc]
    rfl
  · rename_i hn
    have e : selections W U M T = ∅ := eq_empty_of_forall_notMem (fun _ h =>
      hn (((mem_selections.mp h).1.free g).subset (mem_selections.mp h).2))
    rw [e,card_empty,Nat.zero_mul]

theorem System.second_perfect (h : System V H) (hv : V.card = 26)
    (hx : x ∈ V) (hy : y ∈ V.erase x \ neighbors H V x) (dy : degree H y = 12) :
    let Q := V.erase x \ {y}
    PairsOn Q (row H Q y) ∧ (row H Q y).biUnion id = Q ∧
      Disjoint (row H (V.erase x) x) (row H Q y) := by
  let Q := V.erase x \ {y}
  have ny : y ∉ Q := fun hz => (mem_sdiff.mp hz).2 (mem_singleton_self _)
  have g := h.row_pairs ny
  obtain ⟨ye,yn⟩ := mem_sdiff.mp hy
  have ne := (mem_erase.mp ye).1
  have same : row H Q y = row H (V.erase y) y := by
    ext p
    rw [mem_row,mem_row]
    refine ⟨fun m => ⟨?_,m.2⟩,fun m => ⟨?_,m.2⟩⟩
    · intro z hz
      obtain ⟨ze,nz⟩ := mem_sdiff.mp (m.1 hz)
      exact mem_erase.mpr ⟨fun e => nz (mem_singleton.mpr e),(mem_erase.mp ze).2⟩
    · intro z hz
      obtain ⟨nz,zv⟩ := mem_erase.mp (m.1 hz)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => yn ((h.neighbor_iff ne).mpr
        ⟨_,m.2.2,mem_insert_of_mem (e ▸ hz),mem_insert_self _ _⟩),zv⟩,
        fun e => nz (mem_singleton.mp e)⟩
  refine ⟨g,eq_of_subset_of_card_le g.union_sub ?_,?_⟩
  · rw [g.union_card,same,h.row_degree,dy]
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ye),card_erase_of_mem hx,hv,card_singleton]
  · apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (h.rows_disjoint (notMem_erase x V) ne.symm) hp
      (mem_row.mpr ⟨(mem_row.mp hq).1.trans sdiff_subset,(mem_row.mp hq).2⟩)

theorem NineCore.exceptional (g : NineCore S H b D P) (h : System V H)
    (hx : x ∈ P) (ny : y ∉ S) (hc : (restrict H (insert y (S.erase x))).card = 13) :
    let L := restrict H (insert y (S.erase x))
    degree L b = 1 ∧ ∀ z ∈ D, degree L z = 2 := by
  have bp : b ∉ P := fun hz => (g.parts hz).2.2 rfl
  refine ⟨by rw [g.outside_degree h hx ny hc g.base bp,g.zero],?_⟩
  intro z hz
  have np : z ∉ P := fun hm => (g.parts hm).2.1 hz
  rw [g.outside_degree h hx ny hc ((mem_restrict.mp g.iso.1).2 hz) np,g.iso.one hz]

end A401266Lean
