import A401266Lean.IncreasingSearch

/-! A trace records the selected points only. A branch skips all smaller available points, so the next point of a prescribed result is forced. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IncreasingSearch

variable {S A W : Points} {k : ℕ} {l r : List ℕ}

def tailFrom (A : Points) (x : ℕ) : Points := A.filter (fun y => x ≤ y)

inductive Trace (H : Family) : Points → Points → ℕ → Points → List ℕ → Prop where
  | stop {S A} : Trace H S A 0 S []
  | take {S A W k x l} (xa : x ∈ A) (room : k + 1 ≤ (tailFrom A x).card)
      (child : Trace H (insert x S) (rest H S A x) k W l) :
      Trace H S A (k + 1) W (x :: l)

theorem Trace.sound (t : Trace H S A k W l) (h : System V H) (g : Valid H S A) :
    S ⊆ W ∧ W \ S ⊆ A ∧ Free H W ∧ W.card = S.card + k := by
  induction t with
  | stop => exact ⟨Subset.rfl,by simp,g.1,by simp⟩
  | @take S A W k x l xa _ _ ih =>
    obtain ⟨sw,sub,fw,cw⟩ := ih (g.step h xa)
    rw [card_insert_of_notMem (g.2 _ xa).1] at cw
    refine ⟨(subset_insert _ _).trans sw,?_,fw,by omega⟩
    intro z hz
    obtain ⟨zw,ns⟩ := mem_sdiff.mp hz
    by_cases zx : z = x
    · exact zx.symm ▸ xa
    · exact (mem_filter.mp (sub (mem_sdiff.mpr ⟨zw,by simp [zx,ns]⟩))).1

theorem Trace.first (t : Trace H S A k W (x :: l)) (h : System V H) (g : Valid H S A) :
    x ∈ W \ S ∧ ∀ y ∈ W \ S, x ≤ y := by
  cases t with
  | take xa _ child =>
    obtain ⟨sw,sub,_⟩ := child.sound h (g.step h xa)
    refine ⟨mem_sdiff.mpr ⟨sw (mem_insert_self _ _),(g.2 _ xa).1⟩,?_⟩
    intro y hy
    obtain ⟨yw,ns⟩ := mem_sdiff.mp hy
    by_cases yx : y = x
    · exact yx.ge
    · exact (mem_filter.mp (sub (mem_sdiff.mpr ⟨yw,by simp [yx,ns]⟩))).2.1.le

theorem Trace.unique (t : Trace H S A k W l) (h : System V H) (g : Valid H S A)
    (u : Trace H S A k W r) : l = r := by
  induction t generalizing r with
  | stop => cases u; rfl
  | @take S A W k x l xa room child ih =>
    cases u with
    | @take _ _ _ _ y _ ya room' child' =>
      obtain ⟨xm,lo⟩ := (Trace.take xa room child).first h g
      obtain ⟨ym,lo'⟩ := (Trace.take ya room' child').first h g
      have eq := le_antisymm (lo _ ym) (lo' _ xm)
      subst y
      exact congrArg (List.cons x) (ih (g.step h xa) child')

theorem complete (sw : S ⊆ W) (wa : W \ S ⊆ A) (fw : Free H W)
    (size : W.card = S.card + k) : ∃ l, Trace H S A k W l := by
  induction k generalizing S A with
  | zero =>
    have eq := eq_of_subset_of_card_le sw (by omega)
    subst W
    exact ⟨[],.stop⟩
  | succ k ih =>
    have cnt : (W \ S).card = k + 1 := by rw [card_sdiff_of_subset sw]; omega
    have pos := card_pos.mp (show 0 < (W \ S).card by omega)
    let x := (W \ S).min' pos
    have xm : x ∈ W \ S := min'_mem _ pos
    obtain ⟨xw,ns⟩ := mem_sdiff.mp xm
    have lt : W \ S ⊆ tailFrom A x := fun z hz => mem_filter.mpr ⟨wa hz,min'_le _ _ hz⟩
    have room : k + 1 ≤ (tailFrom A x).card := cnt ▸ card_le_card lt
    have sub : W \ insert x S ⊆ rest H S A x := by
      intro z hz
      obtain ⟨zw,ne⟩ := mem_sdiff.mp hz
      simp only [mem_insert,not_or] at ne
      have mz := mem_filter.mp (lt (mem_sdiff.mpr ⟨zw,ne.2⟩))
      refine mem_filter.mpr ⟨mz.1,lt_of_le_of_ne mz.2 (Ne.symm ne.1),?_⟩
      intro y ys ht
      exact fw _ ht (by simp [insert_subset_iff,xw,zw,sw ys])
    obtain ⟨l,t⟩ := ih (insert_subset xw sw) sub (by rw [card_insert_of_notMem ns]; omega)
    exact ⟨_,.take (wa xm) room t⟩

theorem enumerates (h : System V H) :
    W ∈ targets V H k ↔ ∃! l, Trace H ∅ V k W l := by
  constructor
  · intro hw
    obtain ⟨s,f,c⟩ := mem_targets.mp hw
    obtain ⟨l,t⟩ := complete (empty_subset W) (by simpa using s : W \ ∅ ⊆ V) f (by simpa using c)
    exact ⟨l,t,fun _ u => u.unique h (valid_start h) t⟩
  · rintro ⟨l,t,_⟩
    obtain ⟨_,s,f,c⟩ := t.sound h (valid_start h)
    exact mem_targets.mpr ⟨by simpa using s,f,by simpa using c⟩

end IncreasingSearch

end A401266Lean
