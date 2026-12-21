import A401266Lean.Links

/-! Counting the restrictions obtained by deleting a point. -/

namespace A401266Lean
open Finset

variable {V : Points} {H : Family}

def degree (H : Family) (x : ℕ) := (H.filter fun t => x ∈ t).card

theorem System.degree_sum (h : System V H) :
    ∑ x ∈ V, degree H x = H.card * 3 := by
  unfold degree
  conv_lhs => simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  conv_lhs => simp only [← sum_filter, ← card_eq_sum_ones]
  apply sum_const_nat
  intro t ht
  have he : V.filter (fun x => x ∈ t) = t := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨h.inside _ ht hx,hx⟩⟩
  rw [he,h.triple t ht]

theorem System.erase_count (h : System V H) (x : ℕ) :
    (restrict H (V.erase x)).card + degree H x = H.card := by
  have he : restrict H (V.erase x) = H.filter (fun t => x ∉ t) := by
    ext t
    rw [mem_restrict,mem_filter]
    refine and_congr_right fun ht => ⟨fun hs hx => notMem_erase _ _ (hs hx),?_⟩
    intro hx y hy
    exact mem_erase.mpr ⟨by rintro rfl; exact hx hy, h.inside _ ht hy⟩
  rw [he,degree,Nat.add_comm]
  exact card_filter_add_card_filter_not _ _

theorem System.deletion_sum (h : System V H) :
    ∑ x ∈ V, (restrict H (V.erase x)).card = H.card * (V.card - 3) := by
  have he : ∑ x ∈ V, ((restrict H (V.erase x)).card + degree H x) = V.card * H.card :=
    sum_const_nat fun x _ => h.erase_count x
  rw [sum_add_distrib,h.degree_sum,Nat.mul_comm V.card] at he
  rw [Nat.mul_sub]
  omega

theorem System.lift_lower (h : System V H) {b : ℕ}
    (hb : ∀ x ∈ V, b ≤ (restrict H (V.erase x)).card) :
    V.card * b ≤ H.card * (V.card - 3) := by
  rw [← h.deletion_sum, ← sum_const_nat (s := V) (f := fun _ => b)
    (m := b) (fun _ _ => rfl)]
  exact sum_le_sum hb

theorem System.delete_max (h : System V H) {c x : ℕ} (hc : H.card ≤ c) (hx : x ∈ V)
    (hm : ∀ y ∈ V, degree H y ≤ degree H x) :
    (restrict H (V.erase x)).card ≤ c * (V.card - 3) / V.card := by
  apply (Nat.le_div_iff_mul_le (card_pos.mpr ⟨x,hx⟩)).mpr
  rw [Nat.mul_comm]
  apply le_trans _ (Nat.mul_le_mul_right (V.card - 3) hc)
  apply h.lift_lower
  intro y hy
  have := hm y hy
  have := h.erase_count x
  have := h.erase_count y
  omega

/-- A lower bound inside a fixed system propagates to the next order, without assumptions on their degree profiles. -/
theorem propagation (h : System V H) {n b c : ℕ}
    (hb : ∀ S ⊆ V, S.card = n → b ≤ (restrict H S).card)
    (hs : ∀ a : ℕ, (n+1)*b ≤ a*((n+1)-3) → c ≤ a) :
    ∀ S ⊆ V, S.card = n+1 → c ≤ (restrict H S).card := by
  intro S hS hn
  apply hs
  have hm := (h.restrictTo S).lift_lower (b := b) (by
    intro x hx
    have he : restrict (restrict H S) (S.erase x) = restrict H (S.erase x) := by
      ext t
      simp only [mem_restrict]
      exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' =>
        ⟨⟨h'.1,h'.2.trans (erase_subset _ _)⟩,h'.2⟩⟩
    rw [he]
    exact hb _ ((erase_subset _ _).trans hS) (by rw [card_erase_of_mem hx,hn]; rfl))
  rwa [hn] at hm

theorem System.from_seventeen (h : System V H) (hv : V.card = 23)
    (hb : ∀ S ⊆ V, S.card = 17 → 28 ≤ (restrict H S).card) : 79 ≤ H.card := by
  have h18 := propagation h (c := 34) hb (by intro a; omega)
  have h19 := propagation h (c := 41) h18 (by intro a; omega)
  have h20 := propagation h (c := 49) h19 (by intro a; omega)
  have h21 := propagation h (c := 58) h20 (by intro a; omega)
  have h22 := propagation h (c := 68) h21 (by intro a; omega)
  have h23 := propagation h (c := 79) h22 (by intro a; omega)
  exact (h23 V Subset.rfl hv).trans (card_le_card (filter_subset _ _))

end A401266Lean
