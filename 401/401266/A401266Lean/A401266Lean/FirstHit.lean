import A401266Lean.RowSearch

/-! Follow the earliest admissible pair belonging to a prescribed solution.
Only the suffix of the trial order is needed for the remaining pairs. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowSearch
variable {E D M : Family} {n : ℕ} {fill : Bool}

theorem first (b : Policy) (hm : Feasible E D M) (hne : M.Nonempty)
    (hc : M.card ≤ n) :
    ∃ p ∈ M, p ∈ b.options E D n ∧ Feasible (after b E D n p) (rest D p) (M.erase p) := by
  obtain ⟨q,hq,hqo⟩ := b.meet E D n M hm hne hc
  obtain ⟨p,hp,hmin⟩ := exists_min_image (M ∩ b.options E D n) (b.rank E D n)
    ⟨q,mem_inter.mpr ⟨hq,hqo⟩⟩
  obtain ⟨hp,ho⟩ := mem_inter.mp hp
  obtain ⟨hs,hd,hit⟩ := hm
  refine ⟨p,hp,ho,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact mem_filter.mpr ⟨hs ha,hd hp ha hne.symm,hne,fun h => hmin a (mem_inter.mpr ⟨ha,h⟩)⟩
  · intro a ha c hc hne
    exact hd (mem_erase.mp ha).2 (mem_erase.mp hc).2 hne
  · intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨a,ha,hs⟩ := hit t ht
    exact ⟨a,mem_erase.mpr ⟨by rintro rfl; exact hn hs,ha⟩,hs⟩

theorem complete (b : Policy) (hm : Feasible E D M) (hc : M.card ≤ n)
    (he : fill = true → M.card = n) :
    ∃ L ⊆ M, Emits b fill E D n L ∧ (fill = true → L = M) := by
  induction n generalizing E D M with
  | zero =>
    have em := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    subst M
    have ed : D = ∅ := by simpa [Hits,eq_empty_iff_forall_notMem] using hm.2.2
    exact ⟨∅,empty_subset _,Emits.done ed (Or.inr rfl),fun _ => rfl⟩
  | succ n ih =>
    by_cases ha : fill = true ∨ D ≠ ∅
    · have hn : M.Nonempty := by
        rcases ha with h | h
        · exact card_pos.mp (by rw [he h]; omega)
        obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr h
        obtain ⟨p,hp,_⟩ := hm.2.2 t ht
        exact ⟨p,hp⟩
      obtain ⟨p,hp,ho,hf⟩ := first b hm hn hc
      have hsize := card_erase_of_mem hp
      obtain ⟨L,hl,hr,heq⟩ := ih hf (by omega) (fun h => by have := he h; omega)
      exact ⟨insert p L,insert_subset hp (hl.trans (erase_subset _ _)),
        Emits.step ha ho hr,fun h => by rw [heq h,insert_erase hp]⟩
    · have hd : D = ∅ := by by_contra h; exact ha (Or.inr h)
      have hf : fill = false := by cases fill <;> simp_all
      exact ⟨∅,empty_subset _,Emits.done hd (Or.inl hf),fun h => (ha (Or.inl h)).elim⟩

theorem exact_iff (b : Policy) :
    Emits b true E D n M ↔ Feasible E D M ∧ M.card = n := by
  constructor
  · intro h
    exact ⟨h.sound.1,h.sound.2.2 rfl⟩
  · rintro ⟨h,hc⟩
    obtain ⟨L,_,hl,he⟩ := complete (fill := true) b h hc.le (fun _ => hc)
    rwa [← he rfl]

end RowSearch

end A401266Lean
