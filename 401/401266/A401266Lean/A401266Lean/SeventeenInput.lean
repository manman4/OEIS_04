import A401266Lean.PackStep
import A401266Lean.ThirteenPicks

/-! Two finite nonexistence inputs, stated explicitly as hypotheses. The reduction
uses six rows on a 17-point restriction of a 23-point system. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def TestOne : Prop :=
  ∀ S : Points, ∀ B : Family, System S B → S.card = 17 → alpha S B ≤ 8 →
    B.card ≤ 27 → ¬Pack S B 8 6

def TestTwo : Prop :=
  ∀ S : Points, ∀ B : Family, System S B → S.card = 17 → alpha S B ≤ 8 →
    B.card = 28 → (∃ x ∈ S, 6 ≤ degree B x) → ¬Pack S B 8 6

def Min17 (V : Points) (H : Family) : Prop :=
  ∀ S ⊆ V, S.card = 17 → 28 ≤ (restrict H S).card ∧
    ((restrict H S).card = 28 → ∀ x ∈ S, degree (restrict H S) x ≤ 5)

theorem System.min17 (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (h1 : TestOne) (h2 : TestTwo) : Min17 V H := by
  intro S hs hc
  have hp := h.pack ha hs (show (V \ S).card = 6 by rw [card_sdiff_of_subset hs,hv,hc])
  have hb := (alpha_restrict_le hs).trans ha
  constructor
  · by_contra! hn
    exact h1 _ _ (h.restrictTo S) hc hb (by omega) hp
  · intro he x hx
    by_contra! hn
    exact h2 _ _ (h.restrictTo S) hc hb he ⟨x,hx,hn⟩ hp

theorem System.sharp_extension (h : System V H) (hb : Min17 V H) (hs : T ⊆ V)
    (ht : T.card = 16) (hx : x ∈ V \ T) (small : (restrict H T).card ≤ 22) :
    29 ≤ (restrict H T).card + (row H T x).card := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  let W := insert x T
  have hw : W.card = 17 := by rw [show W = insert x T from rfl,card_insert_of_notMem hn,ht]
  obtain ⟨hc,he⟩ := hb W (insert_subset hx hs) hw
  have hr : row (restrict H W) T x = row H T x := by
    ext p
    simp only [mem_row,mem_restrict]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2,insert_subset_insert _ h.1⟩⟩
  have hw' : W.erase x = T := erase_insert hn
  have g := h.restrictTo W
  have hd := g.row_degree x
  rw [hw',hr] at hd
  have hm := g.erase_count x
  rw [hw',restrict_again H (show T ⊆ W from subset_insert _ _)] at hm
  by_contra! lo
  have := he (by omega) x (mem_insert_self _ _)
  omega

theorem System.perfect16 (h : System V H) (hv : V.card = 23) (hb : Min17 V H)
    (hs : T ⊆ V) (ht : T.card = 16) (small : (restrict H T).card ≤ 21) :
    (restrict H T).card = 21 ∧ ∀ x ∈ V \ T, (row H T x).card = 8 := by
  have aux (x : ℕ) (hx : x ∈ V \ T) :
      (restrict H T).card = 21 ∧ (row H T x).card = 8 := by
    have := h.sharp_extension hb hs ht hx (by omega)
    have := h.row_size (mem_sdiff.mp hx).2
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (V \ T).card by rw [card_sdiff_of_subset hs,hv,ht]; decide)
  exact ⟨(aux z hz).1,fun x hx => (aux x hx).2⟩

end A401266Lean
