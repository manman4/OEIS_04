import A401266Lean.Cover
import A401266Lean.Deletion

/-! Unused pairs, degrees and the inverse of a maximum-degree deletion. -/

namespace A401266Lean
open Finset

variable {H : Family} {S V : Points} {x : ℕ}

theorem System.cover_iff (h : System V H) (S : Points) :
    (∀ t ∈ H, ∃ y ∈ t, y ∈ S) ↔ Free H (V \ S) := by
  constructor
  · intro hc t ht hsub
    obtain ⟨y,hy,hys⟩ := hc t ht
    exact (mem_sdiff.mp (hsub hy)).2 hys
  · intro hf t ht
    by_contra! hn
    exact hf t ht fun y hy => mem_sdiff.mpr ⟨h.inside t ht hy,hn y hy⟩

theorem System.pair_count (h : System V H) :
    (unused H V).card + H.card * 3 = V.card.choose 2 := by
  let pairs := fun t : Points => t.powersetCard 2
  have hd : (H : Set Points).PairwiseDisjoint pairs := by
    intro a ha b hb hn
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpa,hc⟩ := mem_powersetCard.mp hp
    exact hn (linear_iff_unique_pair.mp h.linear p hc a ha b hb hpa (mem_powersetCard.mp hq).1)
  have he : (H.biUnion pairs).card = H.card * 3 := by
    rw [card_biUnion hd]
    apply sum_const_nat
    intro t ht
    rw [show pairs t = t.powersetCard 2 from rfl, card_powersetCard, h.triple t ht]
    decide
  have hs : H.biUnion pairs ⊆ V.powersetCard 2 := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hp.trans (h.inside _ ht),hc⟩
  have hu : unused H V = V.powersetCard 2 \ H.biUnion pairs := by
    ext p
    simp only [unused,mem_filter,mem_sdiff,mem_biUnion,pairs,mem_powersetCard]
    grind
  have hlo := card_le_card hs
  rw [hu, ← he,card_sdiff_of_subset hs,Nat.sub_add_cancel hlo,card_powersetCard]

theorem System.row_degree (h : System V H) (x : ℕ) :
    (row H (V.erase x) x).card = degree H x := by
  let A := H.filter fun t => x ∈ t
  have he : (row H (V.erase x) x).image (insert x) = A := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(mem_row.mp hp).2.2,mem_insert_self _ _⟩
    · intro ht
      obtain ⟨ht,hx⟩ := mem_filter.mp ht
      refine mem_image.mpr ⟨t.erase x,mem_row.mpr ⟨erase_subset_erase _ (h.inside _ ht),
        ?_,by rwa [insert_erase hx]⟩,insert_erase hx⟩
      rw [card_erase_of_mem hx,h.triple _ ht]
  have hinj : Set.InjOn (insert x) (row H (V.erase x) x : Set Points) := by
    intro p hp q hq heq
    have hp' : x ∉ p := fun hx => notMem_erase x V ((mem_row.mp hp).1 hx)
    have hq' : x ∉ q := fun hx => notMem_erase x V ((mem_row.mp hq).1 hx)
    simpa [hp',hq'] using congrArg (fun t : Points => t.erase x) heq
  change _ = A.card
  rw [← he, card_image_of_injOn hinj]

def neighbors (H : Family) (V : Points) (x : ℕ) : Points :=
  (row H (V.erase x) x).biUnion id

theorem System.neighbor_card (h : System V H) (x : ℕ) :
    (neighbors H V x).card = degree H x * 2 := by
  unfold neighbors
  rw [card_biUnion (h.row_matching (notMem_erase x V)), ← h.row_degree x]
  exact sum_const_nat fun p hp => (mem_row.mp hp).2.1

theorem System.unused_degree (h : System V H) (hx : x ∈ V) :
    (V.erase x \ neighbors H V x).card = V.card - 1 - degree H x * 2 := by
  have hs : neighbors H V x ⊆ V.erase x := by
    intro y hy
    obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
    exact (mem_row.mp hp).1 hy
  rw [card_sdiff_of_subset hs,card_erase_of_mem hx,h.neighbor_card]

theorem System.degree_bound (h : System V H) (hx : x ∈ V) :
    degree H x * 2 ≤ V.card - 1 := by
  have he := h.row_size (notMem_erase x V)
  rwa [h.row_degree,card_erase_of_mem hx] at he

theorem System.degree_erase (h : System V H) {y : ℕ} (hne : y ≠ x) :
    degree (restrict H (V.erase x)) y + (if y ∈ neighbors H V x then 1 else 0) =
      degree H y := by
  let A := H.filter fun t => y ∈ t
  let B := A.filter fun t => x ∈ t
  have hsub : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    simp only [B,A,mem_filter] at hp hq
    exact linear_iff_unique_pair.mp h.linear {y,x} (card_eq_two.mpr ⟨_,_,hne,rfl⟩)
      _ hp.1.1 _ hq.1.1 (insert_subset hp.1.2 (singleton_subset_iff.mpr hp.2))
      (insert_subset hq.1.2 (singleton_subset_iff.mpr hq.2))
  have hi : y ∈ neighbors H V x ↔ B.Nonempty := by
    constructor
    · intro hy
      obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
      exact ⟨insert x p, mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_row.mp hp).2.2,mem_insert_of_mem hy⟩,mem_insert_self _ _⟩⟩
    · rintro ⟨t,ht⟩
      simp only [B,A,mem_filter] at ht
      exact mem_biUnion.mpr ⟨t.erase x,mem_row.mpr
        ⟨erase_subset_erase _ (h.inside _ ht.1.1),by rw [card_erase_of_mem ht.2,h.triple _ ht.1.1],
          by rw [insert_erase ht.2]; exact ht.1.1⟩,mem_erase.mpr ⟨hne,ht.1.2⟩⟩
  have he : (restrict H (V.erase x)).filter (fun t => y ∈ t) = A.filter (fun t => x ∉ t) := by
    ext t
    simp only [A,mem_filter,mem_restrict]
    constructor
    · rintro ⟨⟨ht,hs⟩,hy⟩
      exact ⟨⟨ht,hy⟩,fun hx => notMem_erase x V (hs hx)⟩
    · rintro ⟨⟨ht,hy⟩,hx⟩
      exact ⟨⟨ht,fun z hz => mem_erase.mpr
        ⟨by rintro rfl; exact hx hz,h.inside t ht hz⟩⟩,hy⟩
  have hb : (if y ∈ neighbors H V x then 1 else 0) = B.card := by
    simp only [hi, ← card_pos]
    split <;> omega
  unfold degree
  rw [he,hb,Nat.add_comm]
  exact card_filter_add_card_filter_not (fun t => x ∈ t)

theorem System.max_degree_iff (h : System V H) (x : ℕ) :
    (∀ y ∈ V, degree H y ≤ degree H x) ↔
      ∀ y ∈ V.erase x, degree (restrict H (V.erase x)) y ≤ degree H x ∧
        (y ∈ neighbors H V x → degree (restrict H (V.erase x)) y < degree H x) := by
  constructor
  · intro hm y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have := hm y hy
    have he := h.degree_erase hne
    split at he <;> grind
  · intro ht y hy
    by_cases he : y = x
    · rw [he]
    have := ht y (mem_erase.mpr ⟨he,hy⟩)
    rw [← h.degree_erase he]
    split <;> grind

end A401266Lean
