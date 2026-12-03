import A403114Lean.TwentyCNF

/-! Extract the homogeneous-set condition from fixed internal edges.
For any set of at least three vertices, at most one of the clique and
independent-set colours is compatible with the two fixed blocks. -/
namespace A403114

def frontPart (s : Finset (Fin 20)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => frontVertex i ∈ s)

def rearPart (s : Finset (Fin 20)) : Finset (Fin 16) :=
  Finset.univ.filter (fun j => rearVertex j ∈ s)

@[simp] theorem mem_frontPart (s : Finset (Fin 20)) (i : Fin 4) :
    i ∈ frontPart s ↔ frontVertex i ∈ s := by simp [frontPart]

@[simp] theorem mem_rearPart (s : Finset (Fin 20)) (j : Fin 16) :
    j ∈ rearPart s ↔ rearVertex j ∈ s := by simp [rearPart]

/-- The two blocks account for every vertex of the set, without overlap. -/
theorem card_parts (s : Finset (Fin 20)) :
    s.card = (frontPart s).card + (rearPart s).card := by
  have heq : s = (frontPart s).image frontVertex ∪ (rearPart s).image rearVertex := by
    ext v
    constructor
    · intro hv
      rcases twenty_vertex_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, (mem_frontPart s i).mpr hv, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, (mem_rearPart s j).mpr hv, rfl⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (mem_frontPart s i).mp hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact (mem_rearPart s j).mp hj
  have hd : Disjoint ((frontPart s).image frontVertex) ((rearPart s).image rearVertex) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hw
    exact frontVertex_ne_rearVertex i j he.symm
  calc
    s.card = ((frontPart s).image frontVertex ∪ (rearPart s).image rearVertex).card := congrArg Finset.card heq
    _ = ((frontPart s).image frontVertex).card + ((rearPart s).image rearVertex).card :=
      Finset.card_union_of_disjoint hd
    _ = (frontPart s).card + (rearPart s).card := by
      rw [Finset.card_image_of_injective _ frontVertex_injective,
        Finset.card_image_of_injective _ rearVertex_injective]

/-- Fixed internal edges compatible with a single colour of all pairs. -/
def FixedColourCompatible (R : SimpleGraph (Fin 16)) (s : Finset (Fin 20))
    (c : Bool) : Prop :=
  (c = true ∨ (frontPart s).card ≤ 1) ∧
    (rearPart s : Set (Fin 16)).Pairwise (fun i j => R.Adj i j ↔ c = true)

instance (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) (c : Bool) : Decidable (FixedColourCompatible R s c) := by
  unfold FixedColourCompatible Set.Pairwise
  infer_instance

/-- A set whose two internal colours are both possible has at most two vertices. -/
theorem card_le_two_of_both_fixed_colours (R : SimpleGraph (Fin 16))
    (s : Finset (Fin 20)) (ht : FixedColourCompatible R s true)
    (hf : FixedColourCompatible R s false) : s.card ≤ 2 := by
  have hfront : (frontPart s).card ≤ 1 := by simpa using hf.1
  have hrear : (rearPart s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hij : R.Adj i j := (ht.2 hi hj hne).mpr rfl
    have hn : false = true := (hf.2 hi hj hne).mp hij
    cases hn
  rw [card_parts]
  omega

/-- Clique conditions separate into the rear clique and true cross edges. -/
theorem clique_cross_iff (R : SimpleGraph (Fin 16)) (b : Fin 4 → Fin 16 → Bool)
    (s : Finset (Fin 20)) :
    (s : Set (Fin 20)).Pairwise (crossGraph R b).Adj ↔
      FixedColourCompatible R s true ∧
        ∀ i ∈ frontPart s, ∀ j ∈ rearPart s, b i j = true := by
  constructor
  · intro h
    refine ⟨⟨Or.inl rfl, ?_⟩, ?_⟩
    · intro i hi j hj hne
      have he := h ((mem_rearPart s i).mp hi) ((mem_rearPart s j).mp hj)
        (fun he => hne (rearVertex_injective he))
      exact ⟨fun _ => rfl, fun _ => (crossGraph_rear_rear R b i j).mp he⟩
    · intro i hi j hj
      exact (crossGraph_front_rear R b i j).mp
        (h ((mem_frontPart s i).mp hi) ((mem_rearPart s j).mp hj)
          (frontVertex_ne_rearVertex i j))
  · rintro ⟨hfixed, hcross⟩ v hv w hw hne
    rcases twenty_vertex_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (crossGraph_front_front R b i j).mpr (fun h => hne (congrArg frontVertex h))
      · exact (crossGraph_front_rear R b i j).mpr
          (hcross i ((mem_frontPart s i).mpr hv) j ((mem_rearPart s j).mpr hw))
    · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (crossGraph R b).symm ((crossGraph_front_rear R b j i).mpr
          (hcross j ((mem_frontPart s j).mpr hw) i ((mem_rearPart s i).mpr hv)))
      · exact (crossGraph_rear_rear R b i j).mpr
          ((hfixed.2 ((mem_rearPart s i).mpr hv) ((mem_rearPart s j).mpr hw)
            (fun h => hne (congrArg rearVertex h))).mpr rfl)

/-- Independent-set conditions separate into at most one front vertex,
a rear independent set, and false cross edges. -/
theorem independent_cross_iff (R : SimpleGraph (Fin 16)) (b : Fin 4 → Fin 16 → Bool)
    (s : Finset (Fin 20)) :
    (s : Set (Fin 20)).Pairwise (fun v w => ¬(crossGraph R b).Adj v w) ↔
      FixedColourCompatible R s false ∧
        ∀ i ∈ frontPart s, ∀ j ∈ rearPart s, b i j = false := by
  constructor
  · intro h
    refine ⟨⟨Or.inr ?_, ?_⟩, ?_⟩
    · apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hne
      exact h ((mem_frontPart s i).mp hi) ((mem_frontPart s j).mp hj)
        (fun he => hne (frontVertex_injective he))
        ((crossGraph_front_front R b i j).mpr hne)
    · intro i hi j hj hne
      have he := h ((mem_rearPart s i).mp hi) ((mem_rearPart s j).mp hj)
        (fun he => hne (rearVertex_injective he))
      constructor
      · intro hij
        exact False.elim (he ((crossGraph_rear_rear R b i j).mpr hij))
      · intro hh
        cases hh
    · intro i hi j hj
      have hn : b i j ≠ true := by
        intro he
        exact h ((mem_frontPart s i).mp hi) ((mem_rearPart s j).mp hj)
          (frontVertex_ne_rearVertex i j) ((crossGraph_front_rear R b i j).mpr he)
      cases hb : b i j <;> simp_all
  · rintro ⟨hfixed, hcross⟩ v hv w hw hne hadj
    rcases twenty_vertex_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hc : (frontPart s).card ≤ 1 := by simpa using hfixed.1
        have he := Finset.card_le_one.mp hc i ((mem_frontPart s i).mpr hv)
          j ((mem_frontPart s j).mpr hw)
        exact hne (congrArg frontVertex he)
      · have he := (crossGraph_front_rear R b i j).mp hadj
        have hf := hcross i ((mem_frontPart s i).mpr hv) j ((mem_rearPart s j).mpr hw)
        simp_all
    · rcases twenty_vertex_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he := (crossGraph_front_rear R b j i).mp ((crossGraph R b).symm hadj)
        have hf := hcross j ((mem_frontPart s j).mpr hw) i ((mem_rearPart s i).mpr hv)
        simp_all
      · have hf := (hfixed.2 ((mem_rearPart s i).mpr hv) ((mem_rearPart s j).mpr hw)
          (fun h => hne (congrArg rearVertex h))).mp ((crossGraph_rear_rear R b i j).mp hadj)
        cases hf

/-- The cross-edge literals still required after the internal colour is fixed. -/
def crossRequirements (s : Finset (Fin 20)) (c : Bool) : List (SignedLiteral CrossPosition) :=
  (List.finRange 4).flatMap (fun i => (List.finRange 16).filterMap (fun j =>
    if frontVertex i ∈ s ∧ rearVertex j ∈ s then some ((i, j), c) else none))

theorem mem_crossRequirements (s : Finset (Fin 20)) (c : Bool)
    (l : SignedLiteral CrossPosition) :
    l ∈ crossRequirements s c ↔
      ∃ i ∈ frontPart s, ∃ j ∈ rearPart s, l = ((i, j), c) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hm : frontVertex i ∈ s ∧ rearVertex j ∈ s
    · rw [if_pos hm] at hj
      exact ⟨i, (mem_frontPart s i).mpr hm.1, j, (mem_rearPart s j).mpr hm.2,
        (Option.some.inj hj).symm⟩
    · rw [if_neg hm] at hj
      cases hj
  · rintro ⟨i, hi, j, hj, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, List.mem_filterMap.mpr ⟨j, by simp, ?_⟩⟩
    rw [if_pos ⟨(mem_frontPart s i).mp hi, (mem_rearPart s j).mp hj⟩]

theorem literalHolds_cross_colour (b : Fin 4 → Fin 16 → Bool)
    (e : CrossPosition) (c : Bool) :
    LiteralHolds (fun e => b e.1 e.2 = true) (e, c) ↔ b e.1 e.2 = c := by
  cases c <;> cases h : b e.1 e.2 <;> simp [LiteralHolds, h]

theorem crossRequirements_iff (s : Finset (Fin 20)) (c : Bool)
    (b : Fin 4 → Fin 16 → Bool) :
    ConditionHolds (fun e => b e.1 e.2 = true) (crossRequirements s c) ↔
      ∀ i ∈ frontPart s, ∀ j ∈ rearPart s, b i j = c := by
  constructor
  · intro h i hi j hj
    exact (literalHolds_cross_colour b (i, j) c).mp
      (h _ ((mem_crossRequirements s c _).mpr ⟨i, hi, j, hj, rfl⟩))
  · intro h l hl
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_crossRequirements s c l).mp hl
    exact (literalHolds_cross_colour b (i, j) c).mpr (h i hi j hj)

/-- Try the colour forced by the fixed internal edges, rejecting mixed fixed colours. -/
def extractedConditions (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj] : TwentyConditions :=
  fun s => if FixedColourCompatible R s true then some (crossRequirements s true)
    else if FixedColourCompatible R s false then some (crossRequirements s false) else none

/-- For three or more vertices the extracted conjunction describes exactly homogeneity. -/
theorem extractedConditions_iff (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj]
    (s : Finset (Fin 20)) (hs : 3 ≤ s.card) (b : Fin 4 → Fin 16 → Bool) :
    Homogeneous (crossGraph R b) (s : Set (Fin 20)) ↔
      OptionalConditionHolds (fun e => b e.1 e.2 = true) (extractedConditions R s) := by
  have hnotboth : ¬(FixedColourCompatible R s true ∧ FixedColourCompatible R s false) := by
    rintro ⟨ht, hf⟩
    have h := card_le_two_of_both_fixed_colours R s ht hf
    omega
  change (_ ∨ _) ↔ _
  rw [clique_cross_iff, independent_cross_iff]
  by_cases ht : FixedColourCompatible R s true
  · have hf : ¬FixedColourCompatible R s false := fun h => hnotboth ⟨ht, h⟩
    simp only [extractedConditions, if_pos ht, OptionalConditionHolds, crossRequirements_iff]
    tauto
  · by_cases hf : FixedColourCompatible R s false
    · simp only [extractedConditions, if_neg ht, if_pos hf, OptionalConditionHolds,
        crossRequirements_iff]
      tauto
    · simp only [extractedConditions, if_neg ht, if_neg hf, OptionalConditionHolds]
      tauto

/-- The extractor represents all four- and five-set homogeneity tests correctly. -/
theorem extractedConditions_correct (R : SimpleGraph (Fin 16)) [DecidableRel R.Adj] :
    TwentyConditionsCorrect R (extractedConditions R) := by
  intro b s hs
  exact extractedConditions_iff R s (by rcases hs with hs | hs <;> omega) b

/-- The extracted conditions suffice for the order-twenty clausal upper bound. -/
theorem a_twenty_le_of_extracted_cnf_unsat {m : ℕ} (h12 : a 12 ≤ 4)
    (R : Fin m → SimpleGraph (Fin 16)) (D : ∀ i, DecidableRel (R i).Adj)
    (hcomplete : RearCatalogueComplete R)
    (hunsat : ∀ i, ¬∃ v : TwentyVariable → Prop,
      TwentyCNFHolds (@extractedConditions (R i) (D i)) v) : a 20 ≤ 6 := by
  exact a_twenty_le_of_cnf_unsat h12 R hcomplete
    (fun i => @extractedConditions (R i) (D i))
    (fun i => @extractedConditions_correct (R i) (D i)) hunsat

/-- Catalogue obligations and the extracted clausal check reach the original values. -/
theorem first_twenty_eight_of_extracted_cnf_unsat {p m : ℕ}
    (R12 : Fin p → SimpleGraph (Fin 12)) (D12 : ∀ i, DecidableRel (R12 i).Adj)
    (parts12 : Fin p → Fin 4 → Finset (Fin 12))
    (hcomplete12 : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R12 i))
    (hchecked12 : catalogueCoversB R12 D12 parts12 = true)
    (R16 : Fin m → SimpleGraph (Fin 16)) (D16 : ∀ i, DecidableRel (R16 i).Adj)
    (hcomplete16 : RearCatalogueComplete R16)
    (hunsat20 : ∀ i, ¬∃ v : TwentyVariable → Prop,
      TwentyCNFHolds (@extractedConditions (R16 i) (D16 i)) v) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i := by
  exact first_twenty_eight_of_cnf_unsat R12 D12 parts12 hcomplete12 hchecked12
    R16 hcomplete16 (fun i => @extractedConditions (R16 i) (D16 i))
    (fun i => @extractedConditions_correct (R16 i) (D16 i)) hunsat20

end A403114
