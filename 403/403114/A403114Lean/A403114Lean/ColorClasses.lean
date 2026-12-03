import A403114Lean.Definitions
import Mathlib.Data.Fin.SuccPred

namespace A403114

/-- Remove the colour class containing the selected vertex and renumber the others. -/
theorem colorable_remove_class {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : Colorable G (k+1)) (v : V) :
    ∃ s : Set V, v ∈ s ∧ Homogeneous G s ∧ Colorable (G.induce sᶜ) k := by
  classical
  obtain ⟨c, hc⟩ := h
  let i := c v
  let s : Set V := {w | c w = i}
  have he (w : {w : V // w ∉ s}) : ∃ j : Fin k, i.succAbove j = c w :=
    Fin.exists_succAbove_eq w.property
  let d : {w : V // w ∉ s} → Fin k := fun w => (he w).choose
  have hd (w : {w : V // w ∉ s}) : i.succAbove (d w) = c w := (he w).choose_spec
  refine ⟨s, rfl, hc i, d, fun j => ?_⟩
  rcases hc (i.succAbove j) with hh | hh
  · left
    intro w hw u hu hne
    apply hh
    · exact (hd w).symm.trans (congrArg i.succAbove hw)
    · exact (hd u).symm.trans (congrArg i.succAbove hu)
    · exact fun heq => hne (Subtype.ext heq)
  · right
    intro w hw u hu hne
    apply hh
    · exact (hd w).symm.trans (congrArg i.succAbove hw)
    · exact (hd u).symm.trans (congrArg i.succAbove hu)
    · exact fun heq => hne (Subtype.ext heq)

/-- A homogeneous class can be joined to a colouring of its complement. -/
theorem colorable_add_class {V : Type*} {G : SimpleGraph V} (s : Set V) {k : ℕ}
    (hs : Homogeneous G s) (h : Colorable (G.induce sᶜ) k) : Colorable G (k+1) := by
  classical
  obtain ⟨c, hc⟩ := h
  let d : V → Fin (k+1) := fun v =>
    if hv : v ∈ s then Fin.last k else (c ⟨v,hv⟩).castSucc
  have hlast (v : V) : d v = Fin.last k ↔ v ∈ s := by
    by_cases hv : v ∈ s
    · simp [d, hv]
    · simp only [d, dif_neg hv]
      have hne : (c ⟨v,hv⟩).castSucc ≠ Fin.last k := by
        intro heq
        have he := congrArg Fin.val heq
        have := (c ⟨v,hv⟩).isLt
        simp only [Fin.val_castSucc, Fin.val_last] at he
        omega
      simp [hne,hv]
  have hcast (j : Fin k) (v : V) (hv : d v = j.castSucc) :
      ∃ hv' : v ∉ s, c ⟨v,hv'⟩ = j := by
    by_cases hvs : v ∈ s
    · have he := congrArg Fin.val hv
      have := j.isLt
      simp [d,hvs] at he
      omega
    · refine ⟨hvs, ?_⟩
      simpa [d,hvs] using hv
  refine ⟨d, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact homogeneous_mono hs (fun _ hv => (hlast _).mp hv)
  · rcases hc j with hh | hh
    · left
      intro v hv w hw hne
      obtain ⟨hv',hvj⟩ := hcast j v hv
      obtain ⟨hw',hwj⟩ := hcast j w hw
      exact hh hvj hwj (fun heq => hne (congrArg Subtype.val heq))
    · right
      intro v hv w hw hne
      obtain ⟨hv',hvj⟩ := hcast j v hv
      obtain ⟨hw',hwj⟩ := hcast j w hw
      exact hh hvj hwj (fun heq => hne (congrArg Subtype.val heq))

end A403114
