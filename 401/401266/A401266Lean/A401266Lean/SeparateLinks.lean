import A401266Lean.TenGroups
import A401266Lean.TwentyThree

/-! Deleting two nonadjacent points and comparing their links. -/

namespace A401266Lean
open Finset

variable {V S T : Points} {H : Family} {x y : ℕ}

theorem System.separate_rows (h : System V H) (ne : x ≠ y) (hn : x ∉ neighbors H V y)
    (ht : T ∈ H) :
    let W := (V.erase y).erase x
    T ∈ restrict H W ∨ (∃ p ∈ row H W x, T = insert x p) ∨
      ∃ p ∈ row H W y, T = insert y p := by
  have no : ¬ (y ∈ T ∧ x ∈ T) := fun a => hn ((h.neighbor_iff ne).mpr ⟨T,ht,a⟩)
  dsimp only
  by_cases hx : x ∈ T
  · refine Or.inr (Or.inl ⟨T.erase x,mem_row.mpr ⟨?_,?_,by rwa [insert_erase hx]⟩,
      (insert_erase hx).symm⟩)
    · intro z hz
      obtain ⟨zx,zt⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨zx,mem_erase.mpr ⟨fun e => no ⟨e ▸ zt,hx⟩,h.inside _ ht zt⟩⟩
    · rw [card_erase_of_mem hx,h.triple _ ht]
  by_cases hy : y ∈ T
  · refine Or.inr (Or.inr ⟨T.erase y,mem_row.mpr ⟨?_,?_,by rwa [insert_erase hy]⟩,
      (insert_erase hy).symm⟩)
    · intro z hz
      obtain ⟨zy,zt⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun e => hx (e ▸ zt),mem_erase.mpr ⟨zy,h.inside _ ht zt⟩⟩
    · rw [card_erase_of_mem hy,h.triple _ ht]
  exact Or.inl (mem_restrict.mpr ⟨ht,fun _ hz => mem_erase.mpr
    ⟨fun e => hx (e ▸ hz),mem_erase.mpr ⟨fun e => hy (e ▸ hz),h.inside _ ht hz⟩⟩⟩)

theorem missed_disjoint (ht : T ∈ restrict H S) (hx : x ∉ S)
    (hm : T ∉ reached (restrict H S) (row H S x)) {p : Points} (hp : p ∈ row H S x) :
    Disjoint T (insert x p) := by
  apply disjoint_left.mpr
  intro z hz hzp
  rcases mem_insert.mp hzp with rfl|hzz
  · exact hx ((mem_restrict.mp ht).2 hz)
  exact hm (mem_reached.mpr ⟨ht,p,hp,z,mem_inter.mpr ⟨hzz,hz⟩⟩)

theorem System.both_links (h : System V H) (hv : V.card = 12)
    (ha : alpha V H ≤ 7) (hc : H.card = 9)
    (hy : y ∈ V) (dy : degree H y = 3) (hx : x ∈ V.erase y)
    (dx : degree H x = 3) (hn : x ∉ neighbors H V y) :
    let W := (V.erase y).erase x
    let K := restrict H W
    let X := row H W x
    let Y := row H W y
    ThreeGroups W K X ∧ ThreeGroups W K Y ∧
      (reached K X).card = 2 ∧ (reached K Y).card = 2 ∧
      (reached K X = reached K Y → ∃ t, Isolated H t) := by
  obtain ⟨ne,hx'⟩ := mem_erase.mp hx
  have hn' : y ∉ neighbors H V x := by
    intro hz
    obtain ⟨t,ht,tx,ty⟩ := (h.neighbor_iff ne.symm).mp hz
    exact hn ((h.neighbor_iff ne).mpr ⟨t,ht,ty,tx⟩)
  obtain ⟨gx,ex⟩ := h.twelve_separate hv ha hc hy dy hx dx hn
  have gy := h.twelve_separate hv ha hc hx' dx (mem_erase.mpr ⟨ne.symm,hy⟩) dy hn'
  dsimp only at gy ⊢
  rw [Finset.erase_right_comm] at gy
  refine ⟨gx,gy.1,ex,gy.2,?_⟩
  intro same
  obtain ⟨t,ht,nt⟩ := gx.leftover ex
  refine ⟨t,(mem_restrict.mp ht).1,?_⟩
  intro u hu nu
  rcases h.separate_rows ne hn hu with hk|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact gx.sep ht hk nu.symm
  · exact missed_disjoint ht (notMem_erase _ _) nt hp
  · rw [same] at nt
    exact missed_disjoint ht (fun hm => notMem_erase _ _ (mem_erase.mp hm).2) nt hp

end A401266Lean
