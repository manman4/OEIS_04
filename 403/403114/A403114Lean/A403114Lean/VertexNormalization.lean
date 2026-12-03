import A403114Lean.TwentyReduction
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Move the selected clique to vertices 0--3 and its complement to vertices 4--19. -/
namespace A403114

/-- The first block consists of the first four vertex labels. -/
def frontVertex (i : Fin 4) : Fin 20 := Fin.castAdd 16 i

/-- The second block consists of the remaining sixteen vertex labels. -/
def rearVertex (j : Fin 16) : Fin 20 := Fin.natAdd 4 j

theorem frontVertex_injective : Function.Injective frontVertex := by
  intro i j h
  exact Fin.ext (congrArg (fun v : Fin 20 => v.val) h)

theorem rearVertex_injective : Function.Injective rearVertex := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  change 4+i.val = 4+j.val at hv
  omega

/-- The two coordinate blocks have no common vertex. -/
theorem frontVertex_ne_rearVertex (i : Fin 4) (j : Fin 16) :
    frontVertex i ≠ rearVertex j := by
  intro h
  have hv := congrArg (fun v : Fin 20 => v.val) h
  have hi := i.isLt
  change i.val = 4+j.val at hv
  omega

/-- These blocks cover the vertex set with the intended numerical labels. -/
theorem twenty_vertex_cases (v : Fin 20) :
    (∃ i, frontVertex i = v) ∨ (∃ j, rearVertex j = v) := by
  obtain ⟨x, hx⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).surjective v
  rcases x with i | j
  · left
    exact ⟨i, by simpa only [frontVertex, finSumFinEquiv_apply_left] using hx⟩
  · right
    exact ⟨j, by simpa only [rearVertex, finSumFinEquiv_apply_right] using hx⟩

/-- Every chosen four-set can be moved onto the first block by a bijection. -/
theorem exists_front_relabelling (s : Finset (Fin 20)) (hs : s.card = 4) :
    ∃ e : Fin 20 ≃ Fin 20,
      (∀ i, e (frontVertex i) ∈ s) ∧ (∀ j, e (rearVertex j) ∉ s) := by
  classical
  have hscard : Fintype.card ↥(s : Set (Fin 20)) = 4 :=
    (@Fintype.card_of_finset' (Fin 20) (s : Set (Fin 20)) s
      (fun _ => Iff.rfl) inferInstance).trans hs
  have hccard : Fintype.card ↥((s : Set (Fin 20))ᶜ) = 16 := by
    simpa only [Fintype.card_fin, hs, Nat.reduceSub] using card_compl_finset s
  let es : Fin 4 ≃ ↥(s : Set (Fin 20)) := (Fintype.equivFinOfCardEq hscard).symm
  let ec : Fin 16 ≃ ↥((s : Set (Fin 20))ᶜ) := (Fintype.equivFinOfCardEq hccard).symm
  let blocks : Fin 4 ⊕ Fin 16 ≃ Fin 20 :=
    (Equiv.sumCongr es ec).trans (Equiv.Set.sumCompl (s : Set (Fin 20)))
  let e : Fin 20 ≃ Fin 20 :=
    (finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm.trans blocks
  refine ⟨e, ?_, ?_⟩
  · intro i
    change blocks ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.castAdd 16 i)) ∈ s
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact (es i).property
  · intro j
    change blocks ((finSumFinEquiv : Fin 4 ⊕ Fin 16 ≃ Fin 20).symm (Fin.natAdd 4 j)) ∉ s
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact (ec j).property

/-- The image of a homogeneous set in a pulled-back graph is homogeneous. -/
theorem homogeneous_image_comap {V W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (f : V → W) (s : Finset V)
    (hs : Homogeneous (G.comap f) (s : Set V)) :
    Homogeneous G ((s.image f : Finset W) : Set W) := by
  rcases hs with hs | hs
  · left
    intro v hv w hw hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    exact hs hi hj (fun h => hne (congrArg f h))
  · right
    intro v hv w hw hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    exact hs hi hj (fun h => hne (congrArg f h))

/-- Induced embeddings preserve the absence of homogeneous sets of a fixed size. -/
theorem no_homogeneous_size_comap {V W : Type*} (G : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) {r : ℕ}
    (hno : ∀ t : Finset W, t.card = r → ¬Homogeneous G (t : Set W)) :
    ∀ s : Finset V, s.card = r → ¬Homogeneous (G.comap f) (s : Set V) := by
  classical
  intro s hs hh
  apply hno (s.image f)
  · simpa only [Finset.card_image_of_injective _ hf] using hs
  · exact homogeneous_image_comap G f s hh

/-- The semantic conditions passed to a finite check in the fixed 4+16 layout. -/
def FixedTwentyCase (K : SimpleGraph (Fin 20)) : Prop :=
  (∀ i j : Fin 4, i ≠ j → K.Adj (frontVertex i) (frontVertex j)) ∧
  (∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous K (u : Set (Fin 20))) ∧
  ∀ t : Finset (Fin 16), t.card = 4 →
    ¬Homogeneous (K.comap rearVertex) (t : Set (Fin 16))

/-- Relabelling puts the selected clique and all remaining restrictions in that layout. -/
theorem exists_fixed_layout (H : SimpleGraph (Fin 20))
    (hfive : ∀ u : Finset (Fin 20), u.card = 5 → ¬Homogeneous H (u : Set (Fin 20)))
    (s : Finset (Fin 20)) (hs : s.card = 4)
    (hclique : (s : Set (Fin 20)).Pairwise H.Adj)
    (hrest : ∀ t : Finset ↥((s : Set (Fin 20))ᶜ), t.card = 4 →
      ¬Homogeneous (H.induce ((s : Set (Fin 20))ᶜ))
        (t : Set ↥((s : Set (Fin 20))ᶜ))) :
    ∃ K : SimpleGraph (Fin 20), cochromaticNumber K = cochromaticNumber H ∧
      FixedTwentyCase K := by
  classical
  obtain ⟨e, hefront, herear⟩ := exists_front_relabelling s hs
  let K := H.comap e
  have heq : cochromaticNumber K = cochromaticNumber H :=
    cochromaticNumber_equiv e (fun _ _ => Iff.rfl)
  refine ⟨K, heq, ?_, ?_, ?_⟩
  · intro i j hne
    apply hclique (hefront i) (hefront j)
    intro h
    exact hne (frontVertex_injective (e.injective h))
  · exact no_homogeneous_size_comap H e e.injective hfive
  · let f : Fin 16 → ↥((s : Set (Fin 20))ᶜ) :=
      fun j => ⟨e (rearVertex j), herear j⟩
    have hf : Function.Injective f := by
      intro i j h
      exact rearVertex_injective (e.injective (congrArg Subtype.val h))
    exact no_homogeneous_size_comap (H.induce ((s : Set (Fin 20))ᶜ)) f hf hrest

/-- Every hypothetical counterexample has a representative with a fixed first clique. -/
theorem fixed_twenty_case_of_seven_le (h12 : a 12 ≤ 4)
    (G : SimpleGraph (Fin 20)) (hseven : 7 ≤ cochromaticNumber G) :
    ∃ K : SimpleGraph (Fin 20), cochromaticNumber K = cochromaticNumber G ∧
      FixedTwentyCase K := by
  obtain ⟨H, heq, hfive, s, hs, hclique, hrest⟩ :=
    normalized_twenty_case_of_seven_le h12 G hseven
  obtain ⟨K, heqK, hK⟩ := exists_fixed_layout H hfive s hs hclique hrest
  exact ⟨K, heqK.trans heq, hK⟩

/-- The finite check may therefore be restricted to the fixed-coordinate cases. -/
theorem a_twenty_le_of_fixed_cases (h12 : a 12 ≤ 4)
    (hfinite : ∀ K : SimpleGraph (Fin 20), FixedTwentyCase K → cochromaticNumber K ≤ 6) :
    a 20 ≤ 6 := by
  apply a_le_iff.mpr
  intro G
  by_contra h
  have hseven : 7 ≤ cochromaticNumber G := by omega
  obtain ⟨K, heq, hK⟩ := fixed_twenty_case_of_seven_le h12 G hseven
  have hu := hfinite K hK
  rw [heq] at hu
  omega

end A403114
