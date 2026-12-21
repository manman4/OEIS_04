import A401266Lean.SeedPair

/-! Only designated pairs can supply labels in the seven selected rows. A triple not covered by the rows and containing no designated pair is forced. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def rowHit (r : ℕ → Family) (J I : Points) : Prop :=
  ∃ x ∈ J, ∃ p ∈ r x, p ⊆ I

def covered15 (r : ℕ → Family) (l : ℕ → Family) (D : Family) (J I : Points) : Prop :=
  rowHit r J I ∨ ∃ p ∈ D, p ⊆ J ∧ ∃ z ∈ I, p ∈ l z

def forced15 (T : Points) (B : Family) (r : ℕ → Family) (D : Family) (J : Points) : Prop :=
  J.card = 3 ∧ (∀ p ∈ D, ¬ p ⊆ J) ∧ ∃ I ∈ targets T B 6, ¬ rowHit r J I

namespace SevenOutside
variable {W J I : Points} {D : Family} (g : SevenOutside V T H D W)
    (h : System V H) (hs : T ⊆ V) (ha : alpha V H ≤ 8)
include g h hs ha

theorem cover (sj : J ⊆ W) (fj : Free H J) (si : I ⊆ T)
    (fi : Free (restrict H T) I) (sz : 9 ≤ J.card + I.card) :
    covered15 (row H T) (row H (V \ T)) D J I := by
  have sub := sj.trans g.sub
  rcases h.mixed_required fj ((free_restrict si).mp fi) (sub.trans sdiff_subset)
    (si.trans hs) (sdiff_disjoint.mono sub si) (by omega) with r|l
  · obtain ⟨x,hx,p,hp,sp⟩ := r
    exact Or.inl ⟨x,hx,p,mem_row.mpr ⟨sp.trans si,(mem_row.mp hp).2⟩,sp⟩
  · obtain ⟨z,hz,p,hp,sp⟩ := l
    have e : p ∈ row H (V \ T) z := mem_row.mpr ⟨sp.trans sub,(mem_row.mp hp).2⟩
    exact Or.inr ⟨p,(g.exactPairs p (h.outside_pair (si hz) e)).mp (sp.trans sj),sp,z,hz,e⟩

theorem forced_block (sj : J ⊆ W) (force : forced15 T (restrict H T) (row H T) D J) :
    J ∈ H := by
  obtain ⟨sz,no,I,hi,miss⟩ := force
  obtain ⟨si,fi,ci⟩ := mem_targets.mp hi
  by_contra hn
  have fj : Free H J := by
    intro t ht st
    exact hn ((eq_of_subset_of_card_le st (by rw [h.triple t ht,sz])) ▸ ht)
  obtain ⟨p,hp,sp,_⟩ := (g.cover h hs ha sj fj si fi (by omega)).resolve_left miss
  exact no p hp sp

theorem forced_disjoint (sj : J ⊆ W) (si : I ⊆ W)
    (fj : forced15 T (restrict H T) (row H T) D J)
    (fi : forced15 T (restrict H T) (row H T) D I) (ne : J ≠ I) : (J ∩ I).card ≤ 1 :=
  h.linear _ (g.forced_block h hs ha sj fj) _ (g.forced_block h hs ha si fi) ne

end SevenOutside

end A401266Lean
