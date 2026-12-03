import A403114Lean.TwelveReduction
import A403114Lean.Complement

/-! Soundness of external catalogues and homogeneous-cover certificates.
Catalogue completeness and successful finite checks remain explicit hypotheses. -/
namespace A403114

/-- A representative is allowed to describe a graph or its complement. -/
def RepresentsOrComplement {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin n ≃ Fin n,
    (∀ v w, G.Adj v w ↔ H.Adj (e v) (e w)) ∨
    (∀ v w, G.Adj v w ↔ Hᶜ.Adj (e v) (e w))

/-- Relabelling and complementation preserve any homogeneous-colour budget. -/
theorem colorable_of_represents_or_complement {n k : ℕ}
    {G H : SimpleGraph (Fin n)} (hr : RepresentsOrComplement G H)
    (hc : Colorable H k) : Colorable G k := by
  obtain ⟨e, he | he⟩ := hr
  · exact colorable_pullback e e.injective he hc
  · exact colorable_pullback e e.injective he ((colorable_compl_iff H k).mpr hc)

/-- Check one proposed homogeneous cover for every indexed catalogue entry.
Adjacency decisions are data supplied with the catalogue, not classical tests. -/
def catalogueCoversB {n k m : ℕ} (R : Fin m → SimpleGraph (Fin n))
    (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin k → Finset (Fin n)) : Bool :=
  let test (i : Fin m) : Bool :=
    letI := D i
    coverB (R i) (parts i)
  decide (∀ i, test i = true)

/-- Successful cover checks prove the upper bound separately for each entry. -/
theorem catalogueCoversB_sound {n k m : ℕ} (R : Fin m → SimpleGraph (Fin n))
    (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin k → Finset (Fin n))
    (hchecked : catalogueCoversB R D parts = true) (i : Fin m) :
    Colorable (R i) k := by
  letI := D i
  have h : ∀ j : Fin m, (letI := D j; coverB (R j) (parts j)) = true := by
    simpa only [catalogueCoversB, decide_eq_true_eq] using hchecked
  exact coverB_sound (R i) (parts i) (h i)

/-- A restricted complete catalogue transfers checked covers to every target graph. -/
theorem colorable_of_complete_catalogue {n k m : ℕ}
    (P : SimpleGraph (Fin n) → Prop) (R : Fin m → SimpleGraph (Fin n))
    (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin k → Finset (Fin n))
    (hcomplete : ∀ G, P G → ∃ i, RepresentsOrComplement G (R i))
    (hchecked : catalogueCoversB R D parts = true)
    (G : SimpleGraph (Fin n)) (hG : P G) : Colorable G k := by
  obtain ⟨i, hi⟩ := hcomplete G hG
  exact colorable_of_represents_or_complement hi
    (catalogueCoversB_sound R D parts hchecked i)

/-- This bounds the original maximum, not just the maximum over the catalogue. -/
theorem a_le_of_complete_catalogue {n k m : ℕ}
    (R : Fin m → SimpleGraph (Fin n)) (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin k → Finset (Fin n))
    (hcomplete : ∀ G, ∃ i, RepresentsOrComplement G (R i))
    (hchecked : catalogueCoversB R D parts = true) : a n ≤ k := by
  apply a_le_iff.mpr
  intro G
  exact cochromaticNumber_le_of_colorable
    (colorable_of_complete_catalogue (fun _ => True) R D parts
      (fun G _ => hcomplete G) hchecked G trivial)

/-- The order-twelve catalogue only needs to cover graphs without homogeneous fours. -/
theorem a_twelve_le_of_catalogue_covers {m : ℕ}
    (R : Fin m → SimpleGraph (Fin 12)) (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin 4 → Finset (Fin 12))
    (hcomplete : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R i))
    (hchecked : catalogueCoversB R D parts = true) : a 12 ≤ 4 := by
  apply a_twelve_le_iff_triple_partitions.mpr
  intro G hno
  apply (colorable_four_iff_triple_partition12 G hno).mp
  exact colorable_of_complete_catalogue _ R D parts hcomplete hchecked G hno

/-- Connect the external order-twelve catalogue obligations to the reported values. -/
theorem first_twenty_eight_of_catalogue_covers_and_upper_twenty {m : ℕ}
    (R : Fin m → SimpleGraph (Fin 12)) (D : ∀ i, DecidableRel (R i).Adj)
    (parts : Fin m → Fin 4 → Finset (Fin 12))
    (hcomplete : ∀ G : SimpleGraph (Fin 12),
      (∀ s : Finset (Fin 12), s.card = 4 → ¬Homogeneous G (s : Set (Fin 12))) →
      ∃ i, RepresentsOrComplement G (R i))
    (hchecked : catalogueCoversB R D parts = true) (h20 : a 20 ≤ 6) :
    ∀ i : Fin 28, a (i.val+1) = reportedValues i :=
  first_twenty_eight_of_upper_twelve_and_twenty
    (a_twelve_le_of_catalogue_covers R D parts hcomplete hchecked) h20

end A403114
