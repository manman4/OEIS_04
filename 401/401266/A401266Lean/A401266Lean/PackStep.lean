import A401266Lean.CoverPacking

/-! A point deletion restricts each covering row and provides one extra row. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

open RowSearch
variable {k t : ℕ} {S : Points} {M : Family}

theorem RowSearch.Feasible.restrictTo (hf : Feasible (unused H V) (targets V H k) M)
    (hs : S ⊆ V) :
    Feasible (unused (restrict H S) S) (targets S (restrict H S) k) (restrict M S) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_restrict.mp hp
    obtain ⟨hc,hn⟩ := mem_filter.mp (hf.1 hp)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht,(mem_powersetCard.mp hc).2⟩,
      fun a ha => hn _ (mem_restrict.mp ha).1⟩
  · intro p hp q hq hn
    exact hf.2.1 (mem_restrict.mp hp).1 (mem_restrict.mp hq).1 hn
  · intro a ha
    obtain ⟨ht,hi,hc⟩ := mem_targets.mp ha
    obtain ⟨p,hp,hu⟩ := hf.2.2 a (mem_targets.mpr
      ⟨ht.trans hs,(free_restrict ht).mp hi,hc⟩)
    exact ⟨p,mem_restrict.mpr ⟨hp,hu.trans ht⟩,hu⟩

theorem Pack.delete (hp : Pack V H k t) (h : System V H)
    (ha : alpha V H ≤ k) (hx : x ∈ V) :
    Pack (V.erase x) (restrict H (V.erase x)) k (t+1) := by
  obtain ⟨r,hr,hd⟩ := hp
  let S := V.erase x
  let a := row H S x
  have sep (i : Fin t) : Disjoint a (restrict (r i) S) := by
    apply disjoint_left.mpr
    intro p hpa hpr
    have hn := (mem_filter.mp ((hr i).1 (mem_restrict.mp hpr).1)).2
    exact hn _ (mem_row.mp hpa).2.2 (subset_insert _ _)
  let f : Fin (t+1) → Family := Fin.cases a (fun i => restrict (r i) S)
  refine ⟨f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h.link_feasible ha (erase_subset _ _) (mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩)
    | succ i => exact (hr i).restrictTo (erase_subset _ _)
  · intro i j hn
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hn rfl).elim
    · exact sep _
    · exact (sep _).symm
    · rename_i i j
      exact (hd i j (fun he => hn (congrArg Fin.succ he))).mono
        (filter_subset _ _) (filter_subset _ _)

theorem Pack.holes (hp : Pack V H k t) (ht : T ∈ targets V H k) :
    t ≤ (unused H T).card := by
  obtain ⟨r,hr,hd⟩ := hp
  choose p hpr hpt using fun i => (hr i).2.2 T ht
  have hi : Function.Injective p := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hd i j hn) (hpr i) (he.symm ▸ hpr j)
  have sub : (univ.image p) ⊆ unused H T := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    obtain ⟨hc,hu⟩ := mem_filter.mp ((hr i).1 (hpr i))
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpt i,(mem_powersetCard.mp hc).2⟩,hu⟩
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fin] using card_le_card sub

end A401266Lean
