import A401266Lean.SideLayers

/-! A free point may be passed over or paired. Stopping with no free points or no remaining budget loses no prescribed matching. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SideLayers

def Visit (E : Family) (W : Points) (n : ℕ) (M : Family) : Prop :=
  (W = ∅ ∨ n = 0 → M = ∅) ∧
  (∀ x ∈ W, 0 < n →
    (x ∉ M.biUnion id ∧ PairsOn (W.erase x) M) ∨
    ∃ y ∈ W.erase x, ({x,y} : Points) ∈ E ∧ ({x,y} : Points) ∈ M ∧
      PairsOn ((W.erase x).erase y) (M.erase {x,y}) ∧
      (M.erase {x,y}).card ≤ n-1 ∧ M.erase {x,y} ⊆ E ∧ insert {x,y} (M.erase {x,y}) = M)

theorem visit {M E : Family} {n : ℕ} (m : PairsOn V M) (sub : M ⊆ E) (room : M.card ≤ n) :
    Visit E V n M := by
  constructor
  · intro endCase
    have le := card_le_card m.union_sub
    rw [m.union_card] at le
    apply card_eq_zero.mp
    rcases endCase with rfl|rfl
    · rw [card_empty] at le; omega
    · omega
  intro x hx _
  by_cases use : x ∈ M.biUnion id
  · obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp use
    change x ∈ p at hx'
    obtain ⟨y,ey⟩ := card_eq_one.mp (show (p.erase x).card = 1 by
      rw [card_erase_of_mem hx',m.size _ hp])
    have yp : y ∈ p.erase x := by rw [ey]; simp
    have eq : p = {x,y} := by rw [← ey,insert_erase hx']
    subst p
    have rem : PairsOn ((V.erase x).erase y) (M.erase {x,y}) := by
      refine ⟨?_,fun _ h => m.size _ (mem_erase.mp h).2,fun _ h _ k =>
        m.sep (mem_erase.mp h).2 (mem_erase.mp k).2⟩
      intro q hq z hz
      obtain ⟨ne,hm⟩ := mem_erase.mp hq
      have away : z ∉ ({x,y} : Points) := disjoint_left.mp (m.sep hm hp ne) hz
      simp only [mem_insert,mem_singleton,not_or] at away
      exact mem_erase.mpr ⟨away.2,mem_erase.mpr ⟨away.1,m.sub q hm hz⟩⟩
    exact Or.inr ⟨y,mem_erase.mpr ⟨(mem_erase.mp yp).1,m.sub _ hp (mem_erase.mp yp).2⟩,
      sub hp,hp,rem,by rw [card_erase_of_mem hp]; omega,(erase_subset _ _).trans sub,insert_erase hp⟩
  · refine Or.inl ⟨use,⟨?_,m.size,m.sep⟩⟩
    intro p hp z hz
    exact mem_erase.mpr ⟨fun e => use (mem_biUnion.mpr ⟨p,hp,e ▸ hz⟩),m.sub _ hp hz⟩

end SideLayers

end A401266Lean
