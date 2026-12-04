import A403114Lean.DegreeOrder
import A403114Lean.Counting

/-! A certified lower bound permits early termination of the subset minimum.
The optimized recurrence uses the same homogeneous parts as the reference DP,
starts with the singleton part, and stops when its incumbent reaches the bound.
All state values are exact, including the empty state. -/
namespace A403114

/-- Match a loop that scans candidates while the incumbent exceeds `lower`. -/
def earlyStopMin (lower : ℕ) : ℕ → List ℕ → ℕ
  | best, values =>
    if best ≤ lower then best else
    match values with
    | [] => best
    | x :: xs => earlyStopMin lower (min best x) xs

/-- No smaller candidate can be missed once a certified lower bound is attained. -/
theorem earlyStopMin_eq_of_minimum (lower optimum best : ℕ) (values : List ℕ)
    (hlower : lower ≤ optimum) (hbest : optimum ≤ best)
    (hvalues : ∀ x ∈ values, optimum ≤ x)
    (hattain : best = optimum ∨ optimum ∈ values) :
    earlyStopMin lower best values = optimum := by
  induction values generalizing best with
  | nil =>
      have he : best = optimum := hattain.resolve_right (by simp)
      simp [earlyStopMin, he]
  | cons x xs ih =>
      by_cases hstop : best ≤ lower
      · have he : best = optimum := by omega
        rw [earlyStopMin, if_pos hstop]
        exact he
      · rw [earlyStopMin, if_neg hstop]
        apply ih
        · exact le_min hbest (hvalues x (by simp))
        · intro y hy
          exact hvalues y (by simp [hy])
        · rcases hattain with he | hm
          · left
            exact min_eq_left (by simpa [he] using hvalues x (by simp)) |>.trans he
          · rcases List.mem_cons.mp hm with he | hm
            · left
              rw [← he, min_eq_right hbest]
            · exact Or.inr hm

/-- The integer expression used by the program is the ceiling of order / h. -/
theorem ceiling_bound_le_cochromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) {h : ℕ} (hh : 0 < h)
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h) :
    (Fintype.card V + h - 1) / h ≤ cochromaticNumber G := by
  have hc := order_le_cochromaticNumber_mul G hmax
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hh).mpr
  have : Fintype.card V + h - 1 < Fintype.card V + h := by omega
  nlinarith

/-- A homogeneous-size bound for the whole graph remains valid in every state. -/
theorem homogeneous_bound_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) {h : ℕ}
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h)
    (t : Set V) [Fintype t] :
    ∀ s : Finset t, Homogeneous (G.induce t) (s : Set t) → s.card ≤ h := by
  classical
  intro s hs
  have himage : Homogeneous G (s.image (fun v : t => (v : V)) : Set V) := by
    rcases hs with hs | hs
    · left
      intro x hx y hy hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hs hu hv (fun he => hne (congrArg Subtype.val he))
    · right
      intro x hx y hy hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hs hu hv (fun he => hne (congrArg Subtype.val he))
  simpa only [Finset.card_image_of_injective s Subtype.val_injective] using hmax _ himage

attribute [local instance] Classical.propDecidable

/-- One DP state may use early stopping with any valid initial part.
The candidate costs are exact values of the smaller states plus one. -/
theorem earlyStop_classChoices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (cost : Set V → ℕ) (lower : ℕ) (initial : Set V)
    (hcost : ∀ s ∈ classChoices G v, cost s = 1 + cochromaticNumber (G.induce sᶜ))
    (hlower : lower ≤ cochromaticNumber G)
    (hinit : initial ∈ classChoices G v) :
    earlyStopMin lower (cost initial) ((classChoices G v).toList.map cost) =
      cochromaticNumber G := by
  classical
  have hmin (s : Set V) (hs : s ∈ classChoices G v) :
      cochromaticNumber G ≤ cost s := by
    rw [hcost s hs]
    have hh := (mem_classChoices G v s).mp hs
    have hc := cochromaticNumber_le_of_colorable
      (colorable_add_class s hh.2 (colorable_cochromaticNumber (G.induce sᶜ)))
    omega
  apply earlyStopMin_eq_of_minimum _ _ _ _ hlower (hmin initial hinit)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hmin s (Finset.mem_toList.mp hs)
  · right
    have hpos := cochromaticNumber_pos G v
    have he : cochromaticNumber G = (cochromaticNumber G - 1) + 1 := by omega
    have hc := colorable_cochromaticNumber G
    rw [he] at hc
    obtain ⟨s, hv, hh, hc⟩ := colorable_remove_class hc v
    have hs := (mem_classChoices G v s).mpr ⟨hv, hh⟩
    have hle := cochromaticNumber_le_of_colorable hc
    have heq : cost s = cochromaticNumber G := by
      have := hmin s hs
      rw [hcost s hs] at *
      omega
    exact List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, heq⟩

/-- Optimized mathematical recurrence: initialize with a singleton candidate,
then scan homogeneous parts only while the incumbent exceeds the ceiling bound. -/
noncomputable def partitionDPEarlyStop (fuel h : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact match fuel with
  | 0 => 0
  | q + 1 =>
      if hempty : Fintype.card V = 0 then 0 else
      let v := Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hempty))
      let cost := fun s : Set V => 1 + partitionDPEarlyStop q h (G.induce sᶜ)
      earlyStopMin ((Fintype.card V + h - 1) / h) (cost {v})
        ((classChoices G v).toList.map cost)

/-- Every recursively computed state remains exact after introducing early stopping. -/
theorem partitionDPEarlyStop_eq_cochromaticNumber (fuel : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {h : ℕ} (hh : 0 < h)
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h)
    (hfuel : Fintype.card V ≤ fuel) :
    partitionDPEarlyStop fuel h G = cochromaticNumber G := by
  classical
  induction fuel generalizing V with
  | zero =>
      have hc := cochromaticNumber_le_card G
      have he : cochromaticNumber G = 0 := by omega
      simp [partitionDPEarlyStop, he]
  | succ q ih =>
      by_cases hempty : Fintype.card V = 0
      · have hc := cochromaticNumber_le_card G
        have he : cochromaticNumber G = 0 := by omega
        simp [partitionDPEarlyStop, hempty, he]
      · let v := Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hempty))
        rw [partitionDPEarlyStop]
        simp only [hempty, dite_false]
        apply earlyStop_classChoices G v
          (fun s => 1 + partitionDPEarlyStop q h (G.induce sᶜ))
          ((Fintype.card V + h - 1) / h) {v}
        · intro s hs
          congr 1
          apply ih _ (homogeneous_bound_induce G hmax sᶜ)
          have := complement_card_lt ((mem_classChoices G v s).mp hs).1
          omega
        · exact ceiling_bound_le_cochromaticNumber G hh hmax
        · apply (mem_classChoices G v {v}).mpr
          refine ⟨rfl, Or.inr ?_⟩
          intro x hx y hy hne
          exact False.elim (hne (hx.trans hy.symm))

/-- The early-stopping and reference recurrences have exactly the same value. -/
theorem partitionDPEarlyStop_eq_partitionDP (fuel : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {h : ℕ} (hh : 0 < h)
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h)
    (hfuel : Fintype.card V ≤ fuel) :
    partitionDPEarlyStop fuel h G = partitionDP fuel G := by
  rw [partitionDPEarlyStop_eq_cochromaticNumber fuel G hh hmax hfuel,
    partitionDP_eq_cochromaticNumber fuel G hfuel]

/-- The program initializes its maximum homogeneous size to one.
The maximum over all homogeneous subsets is a valid bound in every state. -/
noncomputable def homogeneousSizeBound {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact max 1 (Finset.univ.sup (fun s : Finset V =>
    if Homogeneous G (s : Set V) then s.card else 0))

theorem homogeneousSizeBound_pos {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 < homogeneousSizeBound G := by
  unfold homogeneousSizeBound
  omega

theorem card_le_homogeneousSizeBound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Finset V) (hs : Homogeneous G (s : Set V)) :
    s.card ≤ homogeneousSizeBound G := by
  classical
  have hb := Finset.le_sup (f := fun t : Finset V =>
    if Homogeneous G (t : Set V) then t.card else 0) (Finset.mem_univ s)
  simpa only [if_pos hs] using hb.trans (le_max_right 1 _)

/-- Degree filtering and early-stopping subset DP together preserve the sequence. -/
theorem a_eq_sup_degree_ordered_earlyStopDP (n : ℕ) :
    a n = (Finset.univ.filter (fun G : SimpleGraph (Fin n) => DegreeOrdered G)).sup
      (fun G => partitionDPEarlyStop n (homogeneousSizeBound G) G) := by
  classical
  rw [a_eq_sup_degree_ordered]
  apply Finset.sup_congr rfl
  intro G _
  exact (partitionDPEarlyStop_eq_cochromaticNumber n G
    (homogeneousSizeBound_pos G) (card_le_homogeneousSizeBound G) (by simp)).symm

end A403114
