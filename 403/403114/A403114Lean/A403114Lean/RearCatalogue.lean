import A403114Lean.VertexNormalization

/-! Permute only the sixteen rear vertices to match a catalogue representative. -/
namespace A403114

/-- Extend a permutation of the rear block by the identity on the first four vertices. -/
def rearPermutation (e : Fin 16 ≃ Fin 16) : Fin 20 ≃ Fin 20 :=
  ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin 4)) e)).trans finSumFinEquiv

theorem rearPermutation_front (e : Fin 16 ≃ Fin 16) (i : Fin 4) :
    rearPermutation e (frontVertex i) = frontVertex i := by
  change finSumFinEquiv (Sum.map id e
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.castAdd 16 i))) = Fin.castAdd 16 i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem rearPermutation_rear (e : Fin 16 ≃ Fin 16) (j : Fin 16) :
    rearPermutation e (rearVertex j) = rearVertex (e j) := by
  change finSumFinEquiv (Sum.map id e
    ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.natAdd 4 j))) = Fin.natAdd 4 (e j)
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem cochromaticNumber_rearPermutation (K : SimpleGraph (Fin 20))
    (e : Fin 16 ≃ Fin 16) :
    cochromaticNumber (K.comap (rearPermutation e)) = cochromaticNumber K :=
  cochromaticNumber_equiv (rearPermutation e) (fun _ _ => Iff.rfl)

/-- All required restrictions survive a permutation inside the rear block. -/
theorem fixedTwentyCase_rearPermutation (K : SimpleGraph (Fin 20))
    (hK : FixedTwentyCase K) (e : Fin 16 ≃ Fin 16) :
    FixedTwentyCase (K.comap (rearPermutation e)) := by
  obtain ⟨hfront, hfive, hfour⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne
    change K.Adj (rearPermutation e (frontVertex i)) (rearPermutation e (frontVertex j))
    rw [rearPermutation_front, rearPermutation_front]
    exact hfront i j hne
  · exact no_homogeneous_size_comap K (rearPermutation e) (rearPermutation e).injective hfive
  · have heq : (K.comap (rearPermutation e)).comap rearVertex =
        (K.comap rearVertex).comap e := by
      ext i j
      change K.Adj (rearPermutation e (rearVertex i)) (rearPermutation e (rearVertex j)) ↔
        K.Adj (rearVertex (e i)) (rearVertex (e j))
      rw [rearPermutation_rear, rearPermutation_rear]
    rw [heq]
    exact no_homogeneous_size_comap (K.comap rearVertex) e e.injective hfour

/-- A rear isomorphism can be realized without disturbing the first clique. -/
theorem exists_layout_with_rear_representative (K : SimpleGraph (Fin 20))
    (hK : FixedTwentyCase K) (R : SimpleGraph (Fin 16))
    (e : Fin 16 ≃ Fin 16)
    (he : ∀ i j, (K.comap rearVertex).Adj i j ↔ R.Adj (e i) (e j)) :
    ∃ L : SimpleGraph (Fin 20), cochromaticNumber L = cochromaticNumber K ∧
      FixedTwentyCase L ∧ L.comap rearVertex = R := by
  let L := K.comap (rearPermutation e.symm)
  refine ⟨L, cochromaticNumber_rearPermutation K e.symm,
    fixedTwentyCase_rearPermutation K hK e.symm, ?_⟩
  ext i j
  change K.Adj (rearPermutation e.symm (rearVertex i))
      (rearPermutation e.symm (rearVertex j)) ↔ R.Adj i j
  rw [rearPermutation_rear, rearPermutation_rear]
  simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using he (e.symm i) (e.symm j)

/-- Completeness of the rear catalogue under ordinary vertex isomorphism. -/
def RearCatalogueComplete {m : ℕ} (R : Fin m → SimpleGraph (Fin 16)) : Prop :=
  ∀ J : SimpleGraph (Fin 16),
    (∀ t : Finset (Fin 16), t.card = 4 → ¬Homogeneous J (t : Set (Fin 16))) →
    ∃ i : Fin m, ∃ e : Fin 16 ≃ Fin 16,
      ∀ u v, J.Adj u v ↔ (R i).Adj (e u) (e v)

/-- Every counterexample can be represented with one of the prescribed rear graphs. -/
theorem fixed_twenty_case_of_rear_catalogue {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (hcomplete : RearCatalogueComplete R)
    (G : SimpleGraph (Fin 20)) (hseven : 7 ≤ cochromaticNumber G) :
    ∃ i : Fin m, ∃ L : SimpleGraph (Fin 20),
      cochromaticNumber L = cochromaticNumber G ∧
      FixedTwentyCase L ∧ L.comap rearVertex = R i := by
  obtain ⟨K, heqK, hK⟩ := fixed_twenty_case_of_seven_le h12 G hseven
  obtain ⟨i, e, he⟩ := hcomplete (K.comap rearVertex) hK.2.2
  obtain ⟨L, heqL, hL, hrear⟩ := exists_layout_with_rear_representative K hK (R i) e he
  exact ⟨i, L, heqL.trans heqK, hL, hrear⟩

/-- No homogeneous four-set has a disjoint homogeneous four-set. -/
def NoDisjointHomogeneousFours (K : SimpleGraph (Fin 20)) : Prop :=
  ∀ s : Finset (Fin 20), s.card = 4 → Homogeneous K (s : Set (Fin 20)) →
    ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
      ¬Homogeneous (K.induce ((s : Set (Fin 20))ᶜ))
        (t : Set ↥((s : Set (Fin 20))ᶜ))

/-- This global restriction holds for every hypothetical counterexample. -/
theorem no_disjoint_homogeneous_fours_of_seven_le (h12 : a 12 ≤ 4)
    (K : SimpleGraph (Fin 20)) (hseven : 7 ≤ cochromaticNumber K) :
    NoDisjointHomogeneousFours K := by
  intro s hs hh t ht hht
  have hu := twenty_le_six_of_two_homogeneous_fours h12 K s hs hh t ht hht
  omega

/-- Only the fixed-rear cases require the external finite computation. -/
theorem a_twenty_le_of_rear_catalogue {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (hcomplete : RearCatalogueComplete R)
    (hfinite : ∀ i : Fin m, ∀ L : SimpleGraph (Fin 20),
      FixedTwentyCase L → NoDisjointHomogeneousFours L →
      L.comap rearVertex = R i → cochromaticNumber L ≤ 6) :
    a 20 ≤ 6 := by
  apply a_le_iff.mpr
  intro G
  by_contra h
  have hseven : 7 ≤ cochromaticNumber G := by omega
  obtain ⟨i, L, heq, hL, hrear⟩ := fixed_twenty_case_of_rear_catalogue h12 R hcomplete G hseven
  have hsevenL : 7 ≤ cochromaticNumber L := by
    rw [heq]
    exact hseven
  have hpairs := no_disjoint_homogeneous_fours_of_seven_le h12 L hsevenL
  have hu := hfinite i L hL hpairs hrear
  rw [heq] at hu
  omega

/-- Both catalogue obligations and the remaining finite checks reach the original data. -/
theorem first_twenty_eight_of_both_catalogues {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (hcomplete16 : RearCatalogueComplete R16)
    (hfinite20 : ∀ i : Fin m, ∀ L : SimpleGraph (Fin 20),
      FixedTwentyCase L → NoDisjointHomogeneousFours L →
      L.comap rearVertex = R16 i → cochromaticNumber L ≤ 6) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  have h12 := a_twelve_le_of_catalogue_covers R12 D12 parts12 hcomplete12 hchecked12
  exact first_twenty_eight_of_upper_twelve_and_twenty h12
    (a_twenty_le_of_rear_catalogue h12 R16 hcomplete16 hfinite20)

end A403114
