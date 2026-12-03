import A403114Lean.UpperBounds

namespace A403114

attribute [local instance] Classical.propDecidable

/-- A finite clique/independent-set bound, for all finite vertex types. -/
def RamseyBound (p q N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
    (∃ s : Finset V, s.card = p ∧ (s : Set V).Pairwise G.Adj) ∨
    (∃ s : Finset V, s.card = q ∧ (s : Set V).Pairwise (fun v w => ¬G.Adj v w))

private theorem pairwise_map_subtype {V : Type*} {r : V → V → Prop}
    {P : V → Prop} (s : Finset {v // P v})
    (hs : (s : Set {v // P v}).Pairwise (fun v w => r v.val w.val)) :
    ((s.map (Function.Embedding.subtype P)) : Set V).Pairwise r := by
  intro v hv w hw hne
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
  exact hs hv' hw' (fun heq => hne (congrArg Subtype.val heq))

private theorem lift_pairwise {V : Type*} {r : V → V → Prop}
    {P : V → Prop} {k : ℕ}
    (h : ∃ s : Finset {v // P v}, s.card = k ∧
      (s : Set {v // P v}).Pairwise (fun v w => r v.val w.val)) :
    ∃ s : Finset V, s.card = k ∧ (s : Set V).Pairwise r := by
  obtain ⟨s,hcard,hs⟩ := h
  refine ⟨s.map (Function.Embedding.subtype P), ?_, pairwise_map_subtype s hs⟩
  simpa using hcard

private theorem insert_pairwise {V : Type*} {r : V → V → Prop}
    (hr : Symmetric r) {P : V → Prop} {v : V} {k : ℕ}
    (hv : ¬P v) (hroot : ∀ w, P w → r v w)
    (h : ∃ s : Finset {w // P w}, s.card = k ∧
      (s : Set {w // P w}).Pairwise (fun a b => r a.val b.val)) :
    ∃ s : Finset V, s.card = k+1 ∧ (s : Set V).Pairwise r := by
  classical
  obtain ⟨s,hcard,hs⟩ := h
  let t := s.map (Function.Embedding.subtype P)
  have ht : (t : Set V).Pairwise r := pairwise_map_subtype s hs
  have hnot : v ∉ t := by
    rintro hmem
    obtain ⟨w,_,heq⟩ := Finset.mem_map.mp hmem
    exact hv (heq ▸ w.property)
  refine ⟨insert v t, by simp [hnot,t,hcard], ?_⟩
  intro a ha b hb hne
  have ha' : a=v ∨ a∈t := Finset.mem_insert.mp ha
  have hb' : b=v ∨ b∈t := Finset.mem_insert.mp hb
  rcases ha' with rfl | hat
  · rcases hb' with rfl | hbt
    · exact False.elim (hne rfl)
    · obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hbt
      exact hroot _ w.property
  · rcases hb' with rfl | hbt
    · obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hat
      exact hr (hroot _ w.property)
    · exact ht hat hbt hne

/-- `R(2,q) ≤ q`, proved directly rather than imported as a numerical fact. -/
theorem ramsey_two (q : ℕ) : RamseyBound 2 q q := by
  intro V _ G hcard
  classical
  by_cases hedge : ∃ v w, G.Adj v w
  · obtain ⟨v,w,hvw⟩ := hedge
    have hne : v ≠ w := by intro h; subst w; exact G.loopless v hvw
    left
    refine ⟨{v,w}, by simp [hne], ?_⟩
    intro a ha b hb hab
    have ha' : a=v ∨ a=w := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (show a ∈ ({v,w} : Finset V) from ha)
    have hb' : b=v ∨ b=w := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (show b ∈ ({v,w} : Finset V) from hb)
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hvw
    · exact G.symm hvw
    · exact False.elim (hab rfl)
  · right
    obtain ⟨s,_,hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hcard)
    refine ⟨s,hs,?_⟩
    intro v _ w _ _ hvw
    exact hedge ⟨v,w,hvw⟩

/-- Complementing a graph interchanges clique and independent-set sizes. -/
theorem ramsey_symm {p q N : ℕ} (h : RamseyBound p q N) : RamseyBound q p N := by
  intro V _ G hcard
  rcases h V Gᶜ hcard with h | h
  · right
    obtain ⟨s,hs,hh⟩ := h
    refine ⟨s,hs,?_⟩
    intro v hv w hw hne
    exact ((G.compl_adj v w).mp (hh hv hw hne)).2
  · left
    obtain ⟨s,hs,hh⟩ := h
    refine ⟨s,hs,?_⟩
    intro v hv w hw hne
    by_contra hnot
    exact hh hv hw hne ((G.compl_adj v w).mpr ⟨hne,hnot⟩)

/-- The elementary recurrence `R(p+1,q+1) ≤ A+B`. -/
theorem ramsey_step {p q A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : RamseyBound p (q+1) A) (h₂ : RamseyBound (p+1) q B) :
    RamseyBound (p+1) (q+1) (A+B) := by
  intro V _ G hcard
  classical
  have hpos : 0 < Fintype.card V := by omega
  let v : V := Classical.choice (Fintype.card_pos_iff.mp hpos)
  by_cases hdeg : A ≤ G.degree v
  · have hn : A ≤ Fintype.card (G.neighborSet v) := by
      simpa [G.card_neighborSet_eq_degree] using hdeg
    rcases h₁ (G.neighborSet v) (G.induce (G.neighborSet v)) hn with h | h
    · left
      apply insert_pairwise G.symm (P := fun w => G.Adj v w)
      · exact G.loopless v
      · exact fun _ hw => hw
      · exact h
    · right
      exact lift_pairwise h
  · have hdeg' : B ≤ Gᶜ.degree v := by
      have heq := G.degree_compl (v := v)
      omega
    have hn : B ≤ Fintype.card (Gᶜ.neighborSet v) := by
      simpa [Gᶜ.card_neighborSet_eq_degree] using hdeg'
    rcases h₂ (Gᶜ.neighborSet v) (G.induce (Gᶜ.neighborSet v)) hn with h | h
    · left
      exact lift_pairwise h
    · right
      apply insert_pairwise (r := fun a b => ¬G.Adj a b) (fun _ _ h h' => h (G.symm h'))
        (P := fun w => Gᶜ.Adj v w)
      · exact Gᶜ.loopless v
      · exact fun w hw => ((G.compl_adj v w).mp hw).2
      · exact h

/-- The only two numerical Ramsey upper bounds required by the propagation. -/
theorem ramsey_three : RamseyBound 3 3 6 :=
  ramsey_step (by decide) (by decide) (ramsey_two 3) (ramsey_symm (ramsey_two 3))

theorem ramsey_three_four : RamseyBound 3 4 10 :=
  ramsey_step (by decide) (by decide) (ramsey_two 4) ramsey_three

theorem ramsey_four : RamseyBound 4 4 20 :=
  ramsey_step (by decide) (by decide) ramsey_three_four (ramsey_symm ramsey_three_four)

theorem exists_homogeneous_three {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ s : Finset (Fin n), s.card = 3 ∧ Homogeneous G (s : Set (Fin n)) := by
  rcases ramsey_three (Fin n) G (by simpa using hn) with ⟨s,hs,hh⟩ | ⟨s,hs,hh⟩
  · exact ⟨s,hs,Or.inl hh⟩
  · exact ⟨s,hs,Or.inr hh⟩

theorem exists_homogeneous_four {n : ℕ} (hn : 20 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ s : Finset (Fin n), s.card = 4 ∧ Homogeneous G (s : Set (Fin n)) := by
  rcases ramsey_four (Fin n) G (by simpa using hn) with ⟨s,hs,hh⟩ | ⟨s,hs,hh⟩
  · exact ⟨s,hs,Or.inl hh⟩
  · exact ⟨s,hs,Or.inr hh⟩

end A403114
