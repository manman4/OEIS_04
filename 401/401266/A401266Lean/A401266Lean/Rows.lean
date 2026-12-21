import A401266Lean.RowData

/-! Independence in the three-row system is equivalent to avoiding
vertical columns and the midpoints from the preceding row. -/

namespace A401266Lean.Rows
open Finset

theorem free_iff (S : Points) :
    Free blocks S ↔ noColumn (slice S 0) (slice S 1) (slice S 2) ∧
      ∀ i ∈ range 3, follows (slice S i) (slice S ((i+1)%3)) := by
  constructor
  · intro hf
    constructor
    · intro x hx hy hz
      apply hf (vertical x) (mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hx).1))
      simp [slice] at hx hy hz
      simp only [vertical,insert_subset_iff,singleton_subset_iff]
      exact ⟨hx.2,hy.2,hz.2⟩
    · intro i hi x hx y hy hn hz
      apply hf (through i x y)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
          ⟨x,(mem_filter.mp hx).1,mem_image_of_mem _
            (mem_erase.mpr ⟨Ne.symm hn,(mem_filter.mp hy).1⟩)⟩⟩)
      · exact insert_subset (mem_filter.mp hx).2 (insert_subset (mem_filter.mp hy).2
          (singleton_subset_iff.mpr (mem_filter.mp hz).2))
  · rintro ⟨hv,hr⟩ t ht hs
    rcases mem_union.mp ht with h | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      simp only [vertical,insert_subset_iff,singleton_subset_iff] at hs
      exact hv x (mem_filter.mpr ⟨hx,by simpa using hs.1⟩)
        (mem_filter.mpr ⟨hx,hs.2.1⟩) (mem_filter.mpr ⟨hx,hs.2.2⟩)
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      simp only [through,insert_subset_iff,singleton_subset_iff] at hs
      exact hr i hi x (mem_filter.mpr ⟨hx,hs.1⟩) y (mem_filter.mpr ⟨hy,hs.2.1⟩)
        (Ne.symm hn) (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),hs.2.2⟩)

theorem slice_sum {S : Points} (hs : S ⊆ range 15) :
    (slice S 0).card + (slice S 1).card + (slice S 2).card = S.card := by
  have he : ∀ i ∈ range 3, (slice S i).card = (S.filter fun x => x / 5 = i).card := by
    intro i hi
    have hh : (slice S i).image (fun x => 5*i+x) = S.filter fun x => x / 5 = i := by
      ext y
      simp only [mem_image, slice, mem_filter, mem_range]
      constructor
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        exact ⟨hy,by omega⟩
      · rintro ⟨hy,he⟩
        have hr : 5*i + y%5 = y := by omega
        exact ⟨y%5,⟨by omega,by rwa [hr]⟩,hr⟩
    rw [← hh,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide)]
  have hh := card_eq_sum_card_fiberwise (s := S) (t := range 3) (f := fun x => x/5)
    (by intro x hx; have := mem_range.mp (hs hx); exact mem_range.mpr (show x / 5 < 3 by omega))
  simpa [sum_range_succ] using hh.symm

private abbrev neighboring (a b : ℕ) :=
  (a ≤ 2 ∨ (a = 3 ∧ b ≤ 2) ∨ (4 ≤ a ∧ b = 0)) ∧
    (b = 5 → a ≤ 1) ∧ (b = 4 → a ≤ 2)

set_option synthInstance.maxSize 10000 in
private theorem profiles : ∀ a ∈ range 6, ∀ b ∈ range 6, ∀ c ∈ range 6,
    a + b + c = 7 → neighboring a b → neighboring b c → neighboring c a →
    (a = 3 ∧ b = 2 ∧ c = 2) ∨ (b = 3 ∧ c = 2 ∧ a = 2) ∨
    (c = 3 ∧ a = 2 ∧ b = 2) := by
  decide +kernel

theorem bound : alpha (range 15) blocks ≤ 6 := by
  by_contra! hn
  obtain ⟨S,hs,hf,h7⟩ := (le_alpha_iff system).mp (show 7 ≤ alpha (range 15) blocks from hn)
  obtain ⟨hv,hr⟩ := (free_iff S).mp hf
  have s (i : ℕ) : slice S i ⊆ range 5 := filter_subset _ _
  have m (i : ℕ) := mem_powerset.mpr (s i)
  have b (i : ℕ) : (slice S i).card ≤ 5 := (card_le_card (s i)).trans (card_range 5).le
  have h01 : follows (slice S 0) (slice S 1) := hr 0 (by decide)
  have h12 : follows (slice S 1) (slice S 2) := hr 1 (by decide)
  have h20 : follows (slice S 2) (slice S 0) := hr 2 (by decide)
  have h0 := sizes _ (m 0) _ (m 1) h01
  have h1 := sizes _ (m 1) _ (m 2) h12
  have h2 := sizes _ (m 2) _ (m 0) h20
  have hsum := (slice_sum hs).trans h7
  have hb (i : ℕ) : (slice S i).card ∈ range 6 := mem_range.mpr (Nat.lt_succ_of_le (b i))
  have pat := profiles _ (hb 0) _ (hb 1) _ (hb 2) hsum h0 h1 h2
  rcases pat with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact no322 _ (mem_powersetCard.mpr ⟨s 0,a⟩) _ (mem_powersetCard.mpr ⟨s 1,b⟩)
      _ (mem_powersetCard.mpr ⟨s 2,c⟩) ⟨h01,h12,h20,hv⟩
  · exact no322 _ (mem_powersetCard.mpr ⟨s 1,a⟩) _ (mem_powersetCard.mpr ⟨s 2,b⟩)
      _ (mem_powersetCard.mpr ⟨s 0,c⟩) ⟨h12,h20,h01,fun x h1 h2 h0 => hv x h0 h1 h2⟩
  · exact no322 _ (mem_powersetCard.mpr ⟨s 2,a⟩) _ (mem_powersetCard.mpr ⟨s 0,b⟩)
      _ (mem_powersetCard.mpr ⟨s 1,c⟩) ⟨h20,h01,h12,fun x h2 h0 h1 => hv x h0 h1 h2⟩

theorem fifteen_upper : f 15 ≤ 6 := by
  simpa using (f_le_alpha system).trans bound

end A401266Lean.Rows
