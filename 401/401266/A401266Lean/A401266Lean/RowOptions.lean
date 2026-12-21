import A401266Lean.FirstHit

/-! Before the last step one may select any one outstanding target or none.
For the last pair one can intersect the options for all outstanding targets. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowSearch

def trials (E C : Family) := E.filter fun p => ∀ t ∈ C, p ⊆ t

theorem trials_meet {E D C M : Family} (hs : C ⊆ D) (hm : Feasible E D M)
    (hn : M.Nonempty) (hc : C.card ≤ 1 ∨ M.card ≤ 1) :
    ∃ p ∈ M, p ∈ trials E C := by
  rcases hc with hc | hc
  · by_cases h : C.Nonempty
    · obtain ⟨t,ht⟩ := h
      obtain ⟨p,hp,hs'⟩ := hm.2.2 t (hs ht)
      refine ⟨p,hp,mem_filter.mpr ⟨hm.1 hp,fun u hu => ?_⟩⟩
      rwa [card_le_one.mp hc _ hu _ ht]
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p,hp,mem_filter.mpr ⟨hm.1 hp,fun t ht => (h ⟨t,ht⟩).elim⟩⟩
  · obtain ⟨p,hp⟩ := hn
    refine ⟨p,hp,mem_filter.mpr ⟨hm.1 hp,fun t ht => ?_⟩⟩
    obtain ⟨q,hq,hs'⟩ := hm.2.2 t (hs ht)
    rwa [card_le_one.mp hc _ hp _ hq]

def byTargets (pick : Family → Family → ℕ → Family)
    (order : Family → Family → ℕ → Points → ℕ)
    (sub : ∀ E D n, pick E D n ⊆ D)
    (size : ∀ E D n, (pick E D n).card ≤ 1 ∨ n ≤ 1) : Policy where
  options E D n := trials E (pick E D n)
  rank := order
  sub _ _ _ := filter_subset _ _
  meet E D n _ hm hn hc := trials_meet (sub E D n) hm hn
    ((size E D n).imp_right fun h => hc.trans h)

variable {D E : Family} {n : ℕ}

def Packed (f : Family → Prop) (t : ℕ) : Prop :=
  ∃ r : Fin t → Family, (∀ i, f (r i)) ∧ ∀ i j, i ≠ j → Disjoint (r i) (r j)

theorem packed_iff (b : Policy) (t : ℕ) :
    Packed (fun M => Feasible E D M ∧ M.card ≤ n) t ↔
      Packed (Emits b false E D n) t := by
  constructor
  · rintro ⟨r,hr,hd⟩
    have aux (i : Fin t) : ∃ L, L ⊆ r i ∧ Emits b false E D n L := by
      obtain ⟨L,hs,hl,_⟩ := complete (fill := false) b (hr i).1 (hr i).2 (by simp)
      exact ⟨L,hs,hl⟩
    choose s hs he using aux
    exact ⟨s,he,fun i j hij => (hd i j hij).mono (hs i) (hs j)⟩
  · rintro ⟨r,hr,hd⟩
    exact ⟨r,fun i => ⟨(hr i).sound.1,(hr i).sound.2.1⟩,hd⟩

theorem empty_targets (b : Policy) (t : ℕ) :
    Packed (Emits b false E ∅ n) t :=
  ⟨fun _ => ∅,fun _ => Emits.done rfl (Or.inl rfl),fun _ _ _ => by simp⟩

theorem distinct_outputs (b : Policy) (hd : D.Nonempty) {t : ℕ} {r : Fin t → Family}
    (hr : ∀ i, Emits b false E D n (r i))
    (hs : ∀ i j, i ≠ j → Disjoint (r i) (r j)) : Function.Injective r := by
  intro i j he
  by_contra h
  obtain ⟨T,ht⟩ := hd
  obtain ⟨p,hp,_⟩ := (hr i).sound.1.2.2 T ht
  exact disjoint_left.mp (hs i j h) hp (he ▸ hp)

end RowSearch

end A401266Lean
