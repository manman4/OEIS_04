import A403114Lean.Paley

namespace A403114

/-- A homogeneous-set size bound is inherited by an induced embedding. -/
theorem homogeneous_card_le_comap {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph W) (f : V → W) (hf : Function.Injective f) {h : ℕ}
    (hmax : ∀ t : Finset W, Homogeneous G (t : Set W) → t.card ≤ h)
    (s : Finset V) (hs : Homogeneous (G.comap f) (s : Set V)) : s.card ≤ h := by
  classical
  have himage : Homogeneous G ((s.image f : Finset W) : Set W) := by
    rcases hs with hs | hs
    · left
      intro x hx y hy hne
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact hs hv hw (fun he => hne (congrArg f he))
    · right
      intro x hx y hy hne
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact hs hv hw (fun he => hne (congrArg f he))
  have := hmax (s.image f) himage
  simpa only [Finset.card_image_of_injective _ hf] using this

/-- Initial induced subgraphs of the explicitly defined order-17 graph. -/
def paleyPrefix (n : ℕ) (hn : n ≤ 17) : SimpleGraph (Fin n) :=
  paley17.comap (Fin.castLE hn)

theorem paleyPrefix_order_le (n : ℕ) (hn : n ≤ 17) :
    n ≤ cochromaticNumber (paleyPrefix n hn)*3 := by
  have hmax (s : Finset (Fin n))
      (hs : Homogeneous (paleyPrefix n hn) (s : Set (Fin n))) : s.card ≤ 3 := by
    apply homogeneous_card_le_comap paley17 (Fin.castLE hn) ?_
      paley17_homogeneous_card_le_three s hs
    intro v w h
    exact Fin.ext (congrArg (fun x : Fin 17 => x.val) h)
  simpa using order_le_cochromaticNumber_mul (paleyPrefix n hn) hmax

theorem five_le_a_thirteen : 5 ≤ a 13 := by
  have h := paleyPrefix_order_le 13 (by decide)
  have := cochromaticNumber_le_a (paleyPrefix 13 (by decide))
  omega

theorem six_le_a_sixteen : 6 ≤ a 16 := by
  have h := paleyPrefix_order_le 16 (by decide)
  have := cochromaticNumber_le_a (paleyPrefix 16 (by decide))
  omega

/-- A nine-vertex induced subgraph used only as an explicit mathematical witness. -/
def witnessNineVertex : Fin 9 → Fin 17 := ![0,1,2,5,6,7,8,9,11]

def witnessNine : SimpleGraph (Fin 9) := paley17.comap witnessNineVertex

instance : DecidableRel witnessNine.Adj := fun _ _ =>
  inferInstanceAs (Decidable (paley17.Adj _ _))

/-- A finite obstruction to partitioning the nine vertices into homogeneous triples. -/
def noTriplePartitionB : Bool :=
  @decide (∀ s ∈ (Finset.univ : Finset (Fin 9)).powersetCard 3,
    homogeneousB witnessNine s = true →
    @decide (∀ t ∈ ((Finset.univ : Finset (Fin 9)) \ s).powersetCard 3,
      ¬(homogeneousB witnessNine t = true ∧
        homogeneousB witnessNine (Finset.univ \ (s ∪ t)) = true))
      Finset.decidableDforallFinset = true) Finset.decidableDforallFinset

theorem witnessNine_no_triple_partition : noTriplePartitionB = true := by
  decide +kernel

/-- A homogeneous part has at most three vertices; this is also checked directly
on the 126 four-element subsets of this particular graph. -/
theorem witnessNine_no_four : noHomogeneousB witnessNine 4 = true := by
  decide +kernel

/-- Three colour classes would all have size three, contradicting the finite
partition certificate. No enumeration of function-valued colours is needed. -/
theorem witnessNine_not_colorable_three : ¬Colorable witnessNine 3 := by
  classical
  rintro ⟨c,hc⟩
  let part : Fin 3 → Finset (Fin 9) := fun i => Finset.univ.filter (fun v => c v=i)
  have hh (i : Fin 3) : Homogeneous witnessNine (part i : Set (Fin 9)) := by
    apply homogeneous_mono (hc i)
    intro v hv
    exact ((Finset.mem_filter (p := fun w : Fin 9 => c w=i) (s := Finset.univ) (a := v)).mp hv).2
  have hb (i : Fin 3) : (part i).card ≤ 3 := by
    have := homogeneous_card_lt_of_noHomogeneousB witnessNine witnessNine_no_four
      (part i) (hh i)
    omega
  have hsum : ∑ i : Fin 3, (part i).card=9 := by
    dsimp [part]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have hsum' : (part 0).card+(part 1).card+(part 2).card=9 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hsum
  have hcard0 : (part 0).card=3 := by omega
  have hcard1 : (part 1).card=3 := by omega
  have hmem0 : part 0 ∈ (Finset.univ : Finset (Fin 9)).powersetCard 3 := by
    simp [hcard0]
  have hsub1 : part 1 ⊆ Finset.univ \ part 0 := by
    intro v hv
    have hv1 : c v=1 := (Finset.mem_filter.mp hv).2
    simp [part,hv1]
  have hmem1 : part 1 ∈ ((Finset.univ : Finset (Fin 9)) \ part 0).powersetCard 3 := by
    exact Finset.mem_powersetCard.mpr ⟨hsub1,hcard1⟩
  have hcompl : Finset.univ \ (part 0 ∪ part 1)=part 2 := by
    ext v
    generalize hcv : c v=j
    fin_cases j <;> simp [part,hcv]
  have hcert : ∀ s ∈ (Finset.univ : Finset (Fin 9)).powersetCard 3,
      homogeneousB witnessNine s = true →
      @decide (∀ t ∈ ((Finset.univ : Finset (Fin 9)) \ s).powersetCard 3,
        ¬(homogeneousB witnessNine t = true ∧
          homogeneousB witnessNine (Finset.univ \ (s ∪ t)) = true))
        Finset.decidableDforallFinset = true := by
    simpa [noTriplePartitionB] using witnessNine_no_triple_partition
  have ht := hcert (part 0) hmem0 ((homogeneousB_iff _ _).mpr (hh 0))
  have ht' : ∀ t ∈ ((Finset.univ : Finset (Fin 9)) \ part 0).powersetCard 3,
      ¬(homogeneousB witnessNine t = true ∧
        homogeneousB witnessNine (Finset.univ \ (part 0 ∪ t)) = true) := by
    simpa using ht
  apply ht' (part 1) hmem1
  exact ⟨(homogeneousB_iff _ _).mpr (hh 1),by
    rw [hcompl]
    exact (homogeneousB_iff _ _).mpr (hh 2)⟩

theorem four_le_a_nine : 4 ≤ a 9 := by
  have hnot : ¬cochromaticNumber witnessNine ≤ 3 := by
    intro h
    exact witnessNine_not_colorable_three
      (colorable_mono h (colorable_cochromaticNumber witnessNine))
  have := cochromaticNumber_le_a witnessNine
  omega

end A403114
