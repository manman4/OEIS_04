import A401266Lean.ShapeFree

/-! For every free selection, each complementary independent base set must hit a row or contain a label. The pair test specializes to intersection over the missed seven-sets. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L J I : Points} {lab : Points → ℕ}

def Labels (H : Family) (X S : Points) (P : Family) (lab : Points → ℕ) :=
  ∀ p ∈ P, lab p ∈ X ∧ p ∈ row H S (lab p)

theorem Pattern.test (m : Pattern Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (ok : Labels H X (kept D E w) (cross D E ∪ links w L) lab)
    (js : J ⊆ kept D E w) (free : Free H J)
    (mi : I ∈ targets (base a b X) (restrict H X) (9 - J.card))
    (miss : ¬ rowHit (row H (base a b X)) J I) :
    ∃ p ∈ cross D E ∪ links w L, p ⊆ J ∧ lab p ∈ I := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨sy,_,_,_,_,_,_,_,eq⟩ := m
  obtain ⟨ib,fi,ci⟩ := mem_targets.mp mi
  rw [← o.base_blocks h] at fi
  have iv : I ⊆ V := ib.trans (by rw [o.base_eq]; exact sdiff_subset)
  have sep : Disjoint J I := Disjoint.mono_right ib (o.separate (js.trans sy)).symm
  rcases h.mixed_required free ((free_restrict ib).mp fi) ((js.trans sy).trans o.inside)
      iv sep (by omega) with ⟨i,hi,p,hp,sub⟩|⟨z,hz,p,hp,sub⟩
  · exact (miss ⟨i,hi,p,mem_row.mpr ⟨sub.trans ib,(mem_row.mp hp).2⟩,sub⟩).elim
  · have r : p ∈ row H (kept D E w) z := mem_row.mpr ⟨sub.trans js,(mem_row.mp hp).2⟩
    have u := (label_iff s h hv sy).mpr ⟨z,ib hz,r⟩
    have t := eq ▸ u
    have same := (unique_labels s h hv sy u).unique (ok p t) ⟨label_in_X s sy (ib hz) r,r⟩
    exact ⟨p,t,sub,same.symm ▸ hz⟩

theorem Pattern.pair_test (m : Pattern Y (restrict H Y) D E w L)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8)
    (ok : Labels H X (kept D E w) (cross D E ∪ links w L) lab)
    (js : J ⊆ kept D E w) (cj : J.card = 2)
    (mi : I ∈ targets (base a b X) (restrict H X) 7)
    (miss : ¬ rowHit (row H (base a b X)) J I) :
    J ∈ cross D E ∪ links w L ∧ lab J ∈ I := by
  obtain ⟨p,hp,sub,hit⟩ := m.test s h hv ha ok js (h.small_free cj.le) (by rwa [cj]) miss
  have eq := eq_of_subset_of_card_le sub (cj.trans (mem_row.mp (ok p hp).2).2.1.symm).le
  exact eq ▸ (show p ∈ cross D E ∪ links w L ∧ lab p ∈ I from ⟨hp,hit⟩)

end LastShapes

end A401266Lean
