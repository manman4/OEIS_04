import A404254Lean.PickEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

def pos6 (f : ℕ → ℕ) (i : ℕ) := f (i % 6)
def next6 (f : ℕ → ℕ) (i : ℕ) := pos6 f (i+1)

namespace CycleOrder
variable (c : G.CycleOrder L 5 f)
include c

theorem posMem (i : ℕ) : pos6 f i ∈ L := c.mem _ (by omega : i % 6 ≤ 5)

theorem posEq (i j : ℕ) : pos6 f i = pos6 f j ↔ i % 6 = j % 6 :=
  ⟨fun h => c.inj _ (by omega : i % 6 ≤ 5) _ (by omega : j % 6 ≤ 5) h,
   fun h => congrArg f h⟩

theorem posAdj (i j : ℕ) : G.adj (pos6 f i) (pos6 f j) ↔
    (i+1) % 6 = j % 6 ∨ (j+1) % 6 = i % 6 := by
  unfold pos6
  rw [c.adj _ (by omega : i % 6 ≤ 5) _ (by omega : j % 6 ≤ 5)]
  omega

theorem posAll (m : t ∈ L) : ∃ i < 6, t = pos6 f i := by
  rw [← c.allV] at m
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have h := mem_range.mp r
  exact ⟨i,h,by rw [pos6,Nat.mod_eq_of_lt h]⟩

theorem ringList : G.EdgeList L 6 (pos6 f) (next6 f) := by
  refine ⟨fun r _ => ⟨c.posMem _,c.posMem _,(c.posAdj _ _).mpr (.inl rfl)⟩,?_⟩
  intro u v m n e
  obtain ⟨i,hi,rfl⟩ := c.posAll m
  obtain ⟨j,hj,rfl⟩ := c.posAll n
  rcases (c.posAdj i j).mp e with h|h
  · exact ⟨i,hi,.inl ⟨rfl,(c.posEq j (i+1)).mpr h.symm⟩⟩
  exact ⟨j,hj,.inr ⟨rfl,(c.posEq i (j+1)).mpr h.symm⟩⟩

theorem oppositeSix (i : ℕ) (m : t ∈ L)
    (a : t ≠ pos6 f (i+1)) (b : ¬G.adj t (pos6 f i)) (d : ¬G.adj t (pos6 f (i+2)))
    (e : ¬G.adj t (pos6 f (i+1))) : t = pos6 f (i+4) := by
  obtain ⟨j,h,rfl⟩ := c.posAll m
  rw [c.posAdj] at b d e
  rw [ne_eq,c.posEq] at a
  rw [c.posEq]
  omega

theorem twoAtSix (i : ℕ) : 2 ≤ (G.nbr L (pos6 f (i+4))).card := by
  have h : pos6 f (i+3) ≠ pos6 f (i+5) := by rw [ne_eq,c.posEq]; omega
  have a : pos6 f (i+3) ∈ G.nbr L (pos6 f (i+4)) :=
    mem_filter.mpr ⟨c.posMem _,(c.posAdj _ _).mpr (.inr rfl)⟩
  have b : pos6 f (i+5) ∈ G.nbr L (pos6 f (i+4)) :=
    mem_filter.mpr ⟨c.posMem _,(c.posAdj _ _).mpr (.inl rfl)⟩
  simpa [h] using card_le_card (insert_subset a (singleton_subset_iff.mpr b))

end CycleOrder
end A404254Lean.Graph
