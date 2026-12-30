
import A404254Lean.Basic

/-! Subsets visited by the increasing-index loops. The arguments are the
exclusive upper bound, the first available index and the remaining size. -/
namespace A404254Lean
open Finset
variable {n k i j : ℕ} {s : Vertices}

def visits (n : ℕ) : ℕ → ℕ → Vertices → Prop
  | _,0,s => s = ∅
  | i,k+1,s => ∃ j ∈ s, i ≤ j ∧ j + (k+1) ≤ n ∧ visits n (j+1) k (s.erase j)

theorem visits_iff : visits n i k s ↔
    s ⊆ range n ∧ s.card = k ∧ ∀ a ∈ s, i ≤ a := by
  induction k generalizing i s with
  | zero =>
    simp only [visits,card_eq_zero]
    exact ⟨fun q => by simp [q],fun q => q.2.1⟩
  | succ k ih =>
    rw [visits]
    constructor
    · rintro ⟨j,m,l,b,h⟩
      obtain ⟨u,c,d⟩ := ih.mp h
      refine ⟨?_,by have := card_erase_add_one m; omega,?_⟩
      · intro a ma
        by_cases e : a = j
        · exact mem_range.mpr (by omega)
        · exact u (mem_erase.mpr ⟨e,ma⟩)
      · intro a ma
        by_cases e : a = j
        · exact e.symm ▸ l
        · exact l.trans (Nat.le_of_lt (d a (mem_erase.mpr ⟨e,ma⟩)))
    · rintro ⟨u,c,d⟩
      obtain ⟨j,m,mn⟩ := exists_min_image s id (card_pos.mp (by omega))
      have a : s ⊆ range n \ range j := by
        intro x hx
        exact mem_sdiff.mpr ⟨u hx,fun e => (show j ≤ x from mn x hx).not_gt (mem_range.mp e)⟩
      have b := card_le_card a
      have w := mem_range.mp (u m)
      rw [card_sdiff_of_subset (range_mono w.le),card_range,card_range] at b
      refine ⟨j,m,d j m,by omega,ih.mpr ⟨Subset.trans (erase_subset ..) u,?_,?_⟩⟩
      · rw [card_erase_of_mem m,c,Nat.add_sub_cancel]
      · intro x hx
        obtain ⟨neq,h⟩ := mem_erase.mp hx
        exact lt_of_le_of_ne (show j ≤ x from mn x h) neq.symm

theorem visits_unique (m : i ∈ s) (q : j ∈ s)
    (a : visits n (i+1) k (s.erase i)) (b : visits n (j+1) k (s.erase j)) : i = j := by
  by_contra d
  have l := (visits_iff.mp a).2.2 j (mem_erase.mpr ⟨Ne.symm d,q⟩)
  have u := (visits_iff.mp b).2.2 i (mem_erase.mpr ⟨d,m⟩)
  omega

def someSubset (n k : ℕ) (test : Vertices → Prop) :=
  ∃ s, visits n 0 k s ∧ test s

theorem someSubset_iff (P : Vertices → Prop) :
    someSubset n k P ↔ ∃ s ⊆ range n, s.card = k ∧ P s := by
  simp [someSubset,visits_iff,and_assoc]

theorem someSubset_large (P : Vertices → Prop) (e : n < k) : ¬someSubset n k P := by
  rw [someSubset_iff]
  rintro ⟨t,h,c,_⟩
  have := card_le_card h
  rw [card_range,c] at this
  omega

end A404254Lean
