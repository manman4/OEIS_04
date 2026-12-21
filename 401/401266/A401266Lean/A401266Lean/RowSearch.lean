import A401266Lean.LinkHalves

/-! A node stores the remaining targets, available pairs and remaining capacity.
Ranks specify the trial order at that node. In exact mode, even a covered
node must fill its remaining places. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowSearch

def Hits (D M : Family) : Prop := ∀ t ∈ D, ∃ p ∈ M, p ⊆ t

def Feasible (E D M : Family) : Prop :=
  M ⊆ E ∧ (M : Set Points).PairwiseDisjoint id ∧ Hits D M

def rest (D : Family) (p : Points) := D.filter fun t => ¬p ⊆ t

structure Policy where
  options : Family → Family → ℕ → Family
  rank : Family → Family → ℕ → Points → ℕ
  sub : ∀ E D n, options E D n ⊆ E
  meet : ∀ E D n M, Feasible E D M → M.Nonempty → M.card ≤ n →
    ∃ p ∈ M, p ∈ options E D n

def after (b : Policy) (E D : Family) (n : ℕ) (p : Points) :=
  E.filter fun q => Disjoint p q ∧ q ≠ p ∧
    (q ∈ b.options E D n → b.rank E D n p ≤ b.rank E D n q)

inductive Emits (b : Policy) (fill : Bool) : Family → Family → ℕ → Family → Prop
  | done {E D n} (covered : D = ∅) (stop : fill = false ∨ n = 0) : Emits b fill E D n ∅
  | step {E D n p M} (active : fill = true ∨ D ≠ ∅) (trial : p ∈ b.options E D (n+1))
      (next : Emits b fill (after b E D (n+1) p) (rest D p) n M) :
      Emits b fill E D (n+1) (insert p M)

variable {E D M : Family} {b : Policy} {fill : Bool} {n : ℕ}

theorem Emits.sound (ho : Emits b fill E D n M) :
    Feasible E D M ∧ M.card ≤ n ∧ (fill = true → M.card = n) := by
  induction ho with
  | done he hs =>
    subst_vars
    exact ⟨⟨empty_subset _,by simp,by simp [Hits]⟩,by simp,by simp; grind⟩
  | @step E D n p M _ ht _ ih =>
    obtain ⟨⟨hs,hsep,hit⟩,hc,hex⟩ := ih
    have hn : p ∉ M := fun hm => (mem_filter.mp (hs hm)).2.2.1 rfl
    rw [card_insert_of_notMem hn]
    refine ⟨⟨insert_subset (b.sub _ _ _ ht) (hs.trans (filter_subset _ _)),?_,?_⟩,
      Nat.succ_le_succ hc,fun h => congrArg Nat.succ (hex h)⟩
    · intro a ha c hc hne
      have ma : a ∈ insert p M := ha
      have mc : c ∈ insert p M := hc
      rcases mem_insert.mp ma with ea | ma
      · subst a
        exact (mem_filter.mp (hs ((mem_insert.mp mc).resolve_left (Ne.symm hne)))).2.1
      rcases mem_insert.mp mc with ec | mc
      · subst c
        exact (mem_filter.mp (hs ma)).2.1.symm
      exact hsep ma mc hne
    · intro t hm
      by_cases h : p ⊆ t
      · exact ⟨p,mem_insert_self _ _,h⟩
      obtain ⟨q,hq,hqt⟩ := hit t (mem_filter.mpr ⟨hm,h⟩)
      exact ⟨q,mem_insert_of_mem hq,hqt⟩

end RowSearch

end A401266Lean
