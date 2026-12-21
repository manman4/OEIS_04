import A401266Lean.LinkSides

/-! If each matching misses just one point, with different omissions, the two endpoints are in the same odd-order path. Every other component is an even cycle. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkComponents
variable {E M N : Family} {C A W : Points} {a b c d : ℕ}

theorem one_gap (k : Component V E C) (s : M ⊆ E)
    (u : V \ M.biUnion id = {a}) : gaps M C = C ∩ {a} := by
  rw [local_gaps k s, ← u]
  ext i
  have hv : i ∈ C → i ∈ V := fun ic => k.sub ic
  simp only [mem_inter,mem_sdiff]
  tauto

theorem kinds (k : Component V (M ∪ N) C) (m : PairsOn V M) (n : PairsOn V N)
    (u : V \ M.biUnion id = {d}) (v : V \ N.biUnion id = {c}) :
    (c ∈ C ∧ d ∈ C ∧ C.card % 2 = 1 ∧ gaps M C = {d} ∧ gaps N C = {c}) ∨
    (c ∉ C ∧ d ∉ C ∧ C.card % 2 = 0 ∧ gaps M C = ∅ ∧ gaps N C = ∅) := by
  have p := k.profile m n
  have r := gap_count m C
  rw [one_gap k subset_union_left u,one_gap k subset_union_right v] at p ⊢
  rw [one_gap k subset_union_left u] at r
  have cut (i : ℕ) : C ∩ {i} = if i ∈ C then {i} else ∅ := by
    ext j
    by_cases ic : i ∈ C <;> simp [ic]
  rw [cut d,cut c] at p ⊢
  rw [cut d] at r
  by_cases dc : d ∈ C <;> by_cases cc : c ∈ C <;> simp [dc,cc] at p r ⊢ <;> omega

theorem only_path (m : PairsOn V M) (n : PairsOn V N)
    (u : V \ M.biUnion id = {d}) (v : V \ N.biUnion id = {c}) (ne : c ≠ d) :
    ∃ P, Component V (M ∪ N) P ∧ c ∈ P ∧ d ∈ P ∧ P.card % 2 = 1 ∧
      gaps M P = {d} ∧ gaps N P = {c} ∧ (gaps M P ∪ gaps N P).card = 2 ∧
      ∀ C, Component V (M ∪ N) C → C ≠ P →
        C.card % 2 = 0 ∧ gaps M C = ∅ ∧ gaps N C = ∅ := by
  have cv : c ∈ V := (mem_sdiff.mp (show c ∈ V \ N.biUnion id by rw [v]; simp)).1
  obtain ⟨P,k,cp⟩ := exists_component (E := M ∪ N)
    (fun p hp => (mem_union.mp hp).elim (m.sub p) (n.sub p)) cv
  obtain ⟨_,dp,odd,g,f⟩ := (kinds k m n u v).resolve_right fun e => e.1 cp
  refine ⟨P,k,cp,dp,odd,g,f,by simp [g,f]; exact card_eq_two.mpr ⟨c,d,ne,rfl⟩,?_⟩
  intro C r diff
  rcases kinds r m n u v with cc|cyc
  · exact (diff (Subset.antisymm (r.contained k.closed cc.1 cp)
      (k.contained r.closed cp cc.1))).elim
  exact cyc.2.2

end LinkComponents

end A401266Lean
