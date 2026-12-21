import A401266Lean.CliquePacking

/-! When the pending targets are empty, the all-sizes generator both emits the current row and continues to extend it. Partial rows are compared only through packing existence. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowSearch

variable {D M E : Family} {n k t : ℕ}

inductive Every (b : Policy) : Family → Family → ℕ → Family → Prop where
  | done {E n} : Every b E ∅ n ∅
  | step {E D n p M} (trial : p ∈ b.options E D (n+1))
      (next : Every b (after b E D (n+1) p) (rest D p) n M) :
      Every b E D (n+1) (insert p M)

theorem every_iff (b : Policy) : Every b E D n M ↔ Feasible E D M ∧ M.card ≤ n := by
  constructor
  · intro out
    induction out with
    | done => exact ⟨⟨empty_subset _,by simp,by simp [Hits]⟩,by simp⟩
    | @step E D n p M trial _ ih =>
      obtain ⟨⟨hs,hd,hit⟩,cap⟩ := ih
      have no : p ∉ M := fun m => (mem_filter.mp (hs m)).2.2.1 rfl
      rw [card_insert_of_notMem no]
      refine ⟨⟨insert_subset (b.sub _ _ _ trial) (hs.trans (filter_subset _ _)),?_,?_⟩,
        Nat.succ_le_succ cap⟩
      · intro q hq r hr ne
        rcases mem_insert.mp hq with rfl|m
        · exact (mem_filter.mp (hs ((mem_insert.mp hr).resolve_left (Ne.symm ne)))).2.1
        rcases mem_insert.mp hr with rfl|u
        · exact (mem_filter.mp (hs m)).2.1.symm
        exact hd m u ne
      · intro a ha
        by_cases sub : p ⊆ a
        · exact ⟨p,mem_insert_self _ _,sub⟩
        obtain ⟨q,m,s⟩ := hit _ (mem_filter.mpr ⟨ha,sub⟩)
        exact ⟨q,mem_insert_of_mem m,s⟩
  · rintro ⟨f,cap⟩
    induction n using Nat.strong_induction_on generalizing E D M with
    | h n ih =>
      by_cases empty : M = ∅
      · subst M
        have de : D = ∅ := by simpa [Hits,eq_empty_iff_forall_notMem] using f.2.2
        subst D
        exact .done
      have pos := nonempty_iff_ne_empty.mpr empty
      obtain ⟨p,hp,trial,sub⟩ := first b f pos cap
      have := card_pos.mpr pos
      cases n with
      | zero => omega
      | succ n =>
        rw [← insert_erase hp]
        exact .step trial (ih _ (Nat.lt_succ_self _) sub (by rw [card_erase_of_mem hp]; omega))

theorem every_capacity (b : Policy) :
    Every b (unused H V) (targets V H k) (V.card / 2) M ↔
      Feasible (unused H V) (targets V H k) M :=
  (every_iff b).trans ⟨And.left,fun m => ⟨m,row_capacity m⟩⟩

theorem every_pack (b c : Policy) :
    Packed (Every b (unused H V) (targets V H k) (V.card / 2)) t ↔
      Packed (Emits c false (unused H V) (targets V H k) (V.card / 2)) t := by
  rw [← pack_search_iff c]
  exact ⟨fun ⟨r,ok,sep⟩ => ⟨r,fun i => (every_capacity b).mp (ok i),sep⟩,
    fun ⟨r,ok,sep⟩ => ⟨r,fun i => (every_capacity b).mpr (ok i),sep⟩⟩

end RowSearch

end A401266Lean
