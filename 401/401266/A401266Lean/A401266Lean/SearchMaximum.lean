import A401266Lean.IncreasingTrace

/-! A search for a maximum may discard a suffix when even taking all available points cannot improve the incumbent. The two children choose or skip the smallest remaining point. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IncreasingSearch
variable {S A W : Points} {k : ℕ}

inductive Bound (H : Family) (k : ℕ) : Points → Points → Prop where
  | prune {S A : Points} (stop : S.card + A.card ≤ k) : Bound H k S A
  | split {S A x} (xa : x ∈ A) (lo : ∀ y ∈ A, x ≤ y)
      (yes : Bound H k (insert x S) (rest H S A x))
      (no : Bound H k S (A.erase x)) : Bound H k S A

theorem Bound.sound (t : Bound H k S A) (sw : S ⊆ W) (wa : W \ S ⊆ A)
    (fw : Free H W) : W.card ≤ k := by
  induction t with
  | prune stop => exact no_improvement sw wa stop
  | @split S A x xa lo _ _ yes no =>
    by_cases xw : x ∈ W
    · apply yes (insert_subset xw sw)
      intro z hz
      obtain ⟨zw,ne⟩ := mem_sdiff.mp hz
      simp only [mem_insert,not_or] at ne
      have za := wa (mem_sdiff.mpr ⟨zw,ne.2⟩)
      refine mem_filter.mpr ⟨za,lt_of_le_of_ne (lo _ za) (Ne.symm ne.1),?_⟩
      intro y ys ht
      exact fw _ ht (by simp [insert_subset_iff,xw,zw,sw ys])
    · apply no sw
      intro z hz
      exact mem_erase.mpr ⟨by rintro rfl; exact xw (mem_sdiff.mp hz).1,wa hz⟩

theorem bounded (h : System V H) (g : Valid H S A) (sv : S ⊆ V) (av : A ⊆ V)
    (maximal : alpha V H ≤ k) : Bound H k S A := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    by_cases stop : S.card + A.card ≤ k
    · exact .prune stop
    have sk := (le_alpha sv g.1).trans maximal
    have pos := card_pos.mp (show 0 < A.card by omega)
    let x := A.min' pos
    have xa : x ∈ A := min'_mem _ pos
    have strict : rest H S A x ⊂ A := by
      refine ⟨filter_subset _ _,fun sub => ?_⟩
      exact (lt_irrefl x) (mem_filter.mp (sub xa)).2.1
    exact .split xa (fun _ hy => min'_le _ _ hy)
      (ih _ strict (g.step h xa) (insert_subset (av xa) sv) (strict.1.trans av))
      (ih _ (erase_ssubset xa) ⟨g.1,fun _ hy => g.2 _ (mem_erase.mp hy).2⟩ sv
        ((erase_subset _ _).trans av))

theorem maximum_iff (h : System V H) :
    alpha V H = k ↔ Bound H k ∅ V ∧ ∃ W l, Trace H ∅ V k W l := by
  constructor
  · intro eq
    obtain ⟨W,sw,fw,cw⟩ := alpha_attained h
    obtain ⟨l,t,_⟩ := (enumerates h).mp (mem_targets.mpr ⟨sw,fw,cw.trans eq⟩)
    exact ⟨bounded h (valid_start h) (empty_subset _) Subset.rfl eq.le,W,l,t⟩
  · rintro ⟨b,W,l,t⟩
    refine le_antisymm (alpha_le.mpr fun U su fu =>
      b.sound (empty_subset U) (sdiff_subset.trans su) fu) ?_
    obtain ⟨_,s,f,c⟩ := t.sound h (valid_start h)
    rw [sdiff_empty] at s
    simp only [card_empty,zero_add] at c
    exact c ▸ le_alpha s f

end IncreasingSearch

end A401266Lean
