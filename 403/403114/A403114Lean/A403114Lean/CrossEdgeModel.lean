import A403114Lean.RearCatalogue

/-! A fixed first clique and fixed rear graph leave exactly 64 cross-edge entries. -/
namespace A403114

theorem cross_positions_card : Fintype.card (Fin 4 × Fin 16) = 64 := by decide

/-- A graph on the two blocks, with arbitrary Boolean cross edges. -/
def sumCrossGraph (R : SimpleGraph (Fin 16)) (b : Fin 4 → Fin 16 → Bool) :
    SimpleGraph (Fin 4 ⊕ Fin 16) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr j => b i j = true
    | Sum.inr i, Sum.inl j => b j i = true
    | Sum.inr i, Sum.inr j => R.Adj i j
  symm := by
    intro u v h
    rcases u with i | i <;> rcases v with j | j
    · exact Ne.symm h
    · exact h
    · exact h
    · exact R.symm h
  loopless := by
    intro v h
    rcases v with i | j
    · exact h rfl
    · exact R.loopless j h

/-- Place the two blocks at their ordinary labels 0--3 and 4--19. -/
def crossGraph (R : SimpleGraph (Fin 16)) (b : Fin 4 → Fin 16 → Bool) :
    SimpleGraph (Fin 20) :=
  (sumCrossGraph R b).comap (finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm

theorem crossGraph_front_front (R : SimpleGraph (Fin 16))
    (b : Fin 4 → Fin 16 → Bool) (i j : Fin 4) :
    (crossGraph R b).Adj (frontVertex i) (frontVertex j) ↔ i ≠ j := by
  change (sumCrossGraph R b).Adj
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.castAdd 16 i))
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.castAdd 16 j)) ↔ i ≠ j
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem crossGraph_front_rear (R : SimpleGraph (Fin 16))
    (b : Fin 4 → Fin 16 → Bool) (i : Fin 4) (j : Fin 16) :
    (crossGraph R b).Adj (frontVertex i) (rearVertex j) ↔ b i j = true := by
  change (sumCrossGraph R b).Adj
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.castAdd 16 i))
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.natAdd 4 j)) ↔ b i j = true
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem crossGraph_rear_rear (R : SimpleGraph (Fin 16))
    (b : Fin 4 → Fin 16 → Bool) (i j : Fin 16) :
    (crossGraph R b).Adj (rearVertex i) (rearVertex j) ↔ R.Adj i j := by
  change (sumCrossGraph R b).Adj
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.natAdd 4 i))
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.natAdd 4 j)) ↔ R.Adj i j
  rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem crossGraph_rear_eq (R : SimpleGraph (Fin 16)) (b : Fin 4 → Fin 16 → Bool) :
    (crossGraph R b).comap rearVertex = R := by
  ext i j
  exact crossGraph_rear_rear R b i j

/-- The front clique, rear graph, and cross entries determine every edge. -/
theorem graph_eq_of_front_rear_cross (K L : SimpleGraph (Fin 20))
    (hK : ∀ i j : Fin 4, i ≠ j → K.Adj (frontVertex i) (frontVertex j))
    (hL : ∀ i j : Fin 4, i ≠ j → L.Adj (frontVertex i) (frontVertex j))
    (hrear : K.comap rearVertex = L.comap rearVertex)
    (hcross : ∀ i j, K.Adj (frontVertex i) (rearVertex j) ↔
      L.Adj (frontVertex i) (rearVertex j)) : K = L := by
  ext v w
  rcases twenty_vertex_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hij : i = j
      · subst j
        simp
      · exact ⟨fun _ => hL i j hij, fun _ => hK i j hij⟩
    · exact hcross i j
  · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨fun h => L.symm ((hcross j i).mp (K.symm h)),
        fun h => K.symm ((hcross j i).mpr (L.symm h))⟩
    · change (K.comap rearVertex).Adj i j ↔ (L.comap rearVertex).Adj i j
      rw [hrear]

/-- Every graph with those fixed blocks is represented by a Boolean cross matrix. -/
theorem exists_crossGraph_representation (K : SimpleGraph (Fin 20))
    (hfront : ∀ i j : Fin 4, i ≠ j → K.Adj (frontVertex i) (frontVertex j))
    (R : SimpleGraph (Fin 16)) (hrear : K.comap rearVertex = R) :
    ∃ b : Fin 4 → Fin 16 → Bool, K = crossGraph R b := by
  classical
  let b : Fin 4 → Fin 16 → Bool := fun i j => decide (K.Adj (frontVertex i) (rearVertex j))
  refine ⟨b, graph_eq_of_front_rear_cross K (crossGraph R b) hfront ?_ ?_ ?_⟩
  · intro i j hne
    exact (crossGraph_front_front R b i j).mpr hne
  · exact hrear.trans (crossGraph_rear_eq R b).symm
  · intro i j
    rw [crossGraph_front_rear]
    simp only [b, decide_eq_true_eq]

/-- Semantic absence of a forbidden cross matrix suffices for the order-twenty bound. -/
theorem a_twenty_le_of_cross_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (hcomplete : RearCatalogueComplete R)
    (hunsat : ∀ i : Fin m, ∀ b : Fin 4 → Fin 16 → Bool,
      ¬(FixedTwentyCase (crossGraph (R i) b) ∧
        NoDisjointHomogeneousFours (crossGraph (R i) b))) : a 20 ≤ 6 := by
  apply a_twenty_le_of_rear_catalogue h12 R hcomplete
  intro i L hL hpairs hrear
  obtain ⟨b, heq⟩ := exists_crossGraph_representation L hL.1 (R i) hrear
  apply False.elim
  apply hunsat i b
  rw [← heq]
  exact ⟨hL, hpairs⟩

/-- The two catalogue interfaces and the 64-entry finite obstruction reach all 28 terms. -/
theorem first_twenty_eight_of_cross_unsat {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (hcomplete16 : RearCatalogueComplete R16)
    (hunsat20 : ∀ i : Fin m, ∀ b : Fin 4 → Fin 16 → Bool,
      ¬(FixedTwentyCase (crossGraph (R16 i) b) ∧
        NoDisjointHomogeneousFours (crossGraph (R16 i) b))) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  exact first_twenty_eight_of_upper_twelve_and_twenty h12
    (a_twenty_le_of_cross_unsat h12 R16 hcomplete16 hunsat20)

end A403114
