import A403114Lean.SmallValues

namespace A403114

/-- Unused colours may be added without changing any nonempty colour class. -/
theorem colorable_mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (h : Colorable G k) : Colorable G l := by
  classical
  obtain ⟨c,hc⟩ := h
  let e : Fin k ↪ Fin l := ⟨Fin.castLE hkl, fun x y h => Fin.ext (congrArg (fun z : Fin l => z.val) h)⟩
  refine ⟨e ∘ c, fun j => ?_⟩
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj
    change Homogeneous G {v | e (c v) = e i}
    convert hc i using 1
    ext v
    exact e.injective.eq_iff
  · right
    intro v hv
    exact False.elim (hj ⟨c v,hv⟩)

def cycleFive : SimpleGraph (Fin 5) where
  Adj v w := (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val
  symm _ _ h := h.symm
  loopless v := by
    fin_cases v <;> decide

instance : DecidableRel cycleFive.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- Exhaustive proof over just 32 two-colour assignments, checked by reduction
in the Lean kernel; no SAT solver or native evaluation is used here. -/
theorem cycleFive_not_colorable_two : ¬Colorable cycleFive 2 := by
  unfold Colorable Homogeneous Set.Pairwise cycleFive
  decide +kernel

theorem cycleFive_lower : 3 ≤ cochromaticNumber cycleFive := by
  have hn : ¬cochromaticNumber cycleFive ≤ 2 := by
    intro h
    exact cycleFive_not_colorable_two (colorable_mono h (colorable_cochromaticNumber _))
  omega

theorem a_five : a 5 = 3 := by
  have hu : a 5 ≤ a 3+1 := by simpa using a_add_two_le 3
  rw [a_three] at hu
  have hl := cycleFive_lower.trans (cochromaticNumber_le_a cycleFive)
  omega

theorem a_six : a 6 = 3 := by
  have hu : a 6 ≤ a 4+1 := by simpa using a_add_two_le 4
  rw [a_four] at hu
  have hl := a_mono (by decide : 5 ≤ 6)
  rw [a_five] at hl
  omega

end A403114
