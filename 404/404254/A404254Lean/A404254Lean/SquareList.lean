import A404254Lean.FiveDuties

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

namespace Leaves
variable (p : G.Leaves L i j) (e : G.adj i j) (c : G.CycleOrder (L \ {i,j}) 3 f)
include p e c

theorem squareList : ∃ a b, G.EdgeList L 5 a b := by
  let a := fun r : ℕ => if r = 4 then i else f r
  let b := fun r : ℕ => if r = 4 then j else f ((r+1)%4)
  refine ⟨a,b,?_,?_⟩
  · intro r h
    by_cases d : r = 4
    · simp [a,b,d,p.a,p.b,e]
    simp only [a,b,if_neg d]
    have y : r ≤ 3 := by omega
    have u : (r+1)%4 ≤ 3 := by omega
    exact ⟨(mem_sdiff.mp (c.mem r y)).1,(mem_sdiff.mp (c.mem _ u)).1,
      (c.adj _ y _ u).mpr (by omega)⟩
  intro u v m n h
  obtain ⟨ai,bj,_⟩ := p.splitEdge e
  have outside : ∀ {t w}, t ∈ ({i,j} : Vertices) → w ∈ L → G.adj t w →
      (t = i ∧ w = j) ∨ (w = i ∧ t = j) := by
    intro t w q l d
    have mem : w ∈ G.nbr L t := mem_filter.mpr ⟨l,d⟩
    rw [mem_insert,mem_singleton] at q
    rcases q with rfl|rfl
    · exact .inl ⟨rfl,mem_singleton.mp (ai ▸ mem)⟩
    exact .inr ⟨mem_singleton.mp (bj ▸ mem),rfl⟩
  by_cases t : u ∈ ({i,j} : Vertices)
  · exact ⟨4,by decide,by simpa [a,b] using outside t n h⟩
  by_cases w : v ∈ ({i,j} : Vertices)
  · exact ⟨4,by decide,by simpa [a,b] using (outside w m (G.symm h)).symm⟩
  have um := mem_sdiff.mpr ⟨m,t⟩
  have vm := mem_sdiff.mpr ⟨n,w⟩
  rw [← c.allV] at um vm
  obtain ⟨r,rr,rfl⟩ := mem_image.mp um
  obtain ⟨o,oo,rfl⟩ := mem_image.mp vm
  have r3 : r ≤ 3 := Nat.le_of_lt_succ (mem_range.mp rr)
  have o3 : o ≤ 3 := Nat.le_of_lt_succ (mem_range.mp oo)
  have d := (c.adj _ r3 _ o3).mp h
  have cases' : (r+1)%4 = o ∨ (o+1)%4 = r := by omega
  rcases cases' with y|y
  · exact ⟨r,by omega,.inl (by simp [a,b,show r ≠ 4 by omega,y])⟩
  exact ⟨o,by omega,.inr (by simp [a,b,show o ≠ 4 by omega,y])⟩

end Leaves
end A404254Lean.Graph
