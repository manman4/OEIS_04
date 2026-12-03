import A403114Lean.Definitions

namespace A403114

/-- Add one new colour for the final vertex. -/
theorem colorable_add_vertex {n k : ℕ} (G : SimpleGraph (Fin (n+1)))
    (h : Colorable (G.comap Fin.castSucc) k) : Colorable G (k+1) := by
  classical
  rcases h with ⟨c, hc⟩
  let d : Fin (n+1) → Fin (k+1) :=
    Fin.lastCases (Fin.last k) (fun v => (c v).castSucc)
  have hlast (v : Fin (n+1)) (hv : d v = Fin.last k) : v = Fin.last n := by
    revert hv
    refine Fin.lastCases ?_ (fun u => ?_) v
    · intro _; rfl
    · intro hv
      have he := congrArg Fin.val hv
      simp [d] at he
      have := (c u).isLt
      omega
  have hcast (i : Fin k) (v : Fin (n+1)) (hv : d v = i.castSucc) :
      ∃ u : Fin n, v = u.castSucc ∧ c u = i := by
    revert hv
    refine Fin.lastCases ?_ (fun u => ?_) v
    · intro hv
      have he := congrArg Fin.val hv
      simp [d] at he
      have := i.isLt
      omega
    · intro hv
      exact ⟨u, rfl, by simpa [d] using hv⟩
  refine ⟨d, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · right
    intro v hv w hw hne
    exact False.elim (hne ((hlast v hv).trans (hlast w hw).symm))
  · rcases hc i with hh | hh
    · left
      intro v hv w hw hne
      obtain ⟨v', rfl, hv'⟩ := hcast i v hv
      obtain ⟨w', rfl, hw'⟩ := hcast i w hw
      exact hh hv' hw' (fun he => hne (congrArg Fin.castSucc he))
    · right
      intro v hv w hw hne
      obtain ⟨v', rfl, hv'⟩ := hcast i v hv
      obtain ⟨w', rfl, hw'⟩ := hcast i w hw
      exact hh hv' hw' (fun he => hne (congrArg Fin.castSucc he))

/-- Adjoining an isolated vertex preserves the old graph as an induced subgraph. -/
def addIsolated {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+1)) :=
  G.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩

@[simp] theorem addIsolated_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    (addIsolated G).Adj v.castSucc w.castSucc ↔ G.Adj v w := by
  simp [addIsolated, SimpleGraph.map_adj]

theorem a_le_succ (n : ℕ) : a n ≤ a (n+1) := by
  apply a_le_iff.mpr
  intro G
  exact (cochromaticNumber_le_of_embedding Fin.castSucc (Fin.castSucc_injective n)
    (fun _ _ => (addIsolated_adj G _ _).symm)).trans
      (cochromaticNumber_le_a (addIsolated G))

theorem a_succ_le (n : ℕ) : a (n+1) ≤ a n + 1 := by
  apply a_le_iff.mpr
  intro G
  have h := cochromaticNumber_le_of_colorable
    (colorable_add_vertex G (colorable_cochromaticNumber (G.comap Fin.castSucc)))
  exact h.trans (Nat.add_le_add_right (cochromaticNumber_le_a (G.comap Fin.castSucc)) 1)

/-- The FORMULA in the OEIS entry, including its stated range. -/
theorem a403114_step {n : ℕ} (hn : 2 ≤ n) :
    a (n-1) ≤ a n ∧ a n ≤ a (n-1)+1 := by
  have heq : n-1+1=n := by omega
  constructor
  · simpa [heq] using a_le_succ (n-1)
  · simpa [heq] using a_succ_le (n-1)

theorem a_mono : Monotone a := monotone_nat_of_le_succ a_le_succ

end A403114
